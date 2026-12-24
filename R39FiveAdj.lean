module
public import R39FiveEncode
@[expose] public section


namespace R39FiveShapes

def edgeTag (k : Fin 10) : Fin 5 × Fin 5 := pairs[k.val]!

theorem tag_sorted : ∀ k : Fin 10, (edgeTag k).1<(edgeTag k).2 := by decide

theorem tag_covers : ∀ i j : Fin 5, i<j → ∃ k : Fin 10, edgeTag k=(i,j) := by decide

theorem tag_unique : ∀ k l : Fin 10, edgeTag k=edgeTag l → k=l := by decide

theorem adj_encode {R : Fin 5 → Fin 5 → Prop} [DecidableRel R]
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a) (i j : Fin 5) :
    adj (encode (fun k => decide (R (edgeTag k).1 (edgeTag k).2))).val i j = true ↔ R i j := by
  let f := fun k => decide (R (edgeTag k).1 (edgeTag k).2)
  have H (a b : Fin 5) : (a,b) ∈ bitEdges (encode f).val ↔ a<b ∧ R a b := by
    unfold bitEdges
    rw [List.mem_filterMap]
    simp only [encode_test]
    constructor
    · rintro ⟨k,_,hk⟩
      change (if f k then some (edgeTag k) else none)=some (a,b) at hk
      by_cases h : R (edgeTag k).1 (edgeTag k).2
      · have e : edgeTag k=(a,b) := by simpa only [show f k=true by simp [f,h],if_true,Option.some.injEq] using hk
        have hf := tag_sorted k
        rw [e] at hf h
        exact ⟨hf,h⟩
      · simp [f,h] at hk
    · rintro ⟨hab,hr⟩
      obtain ⟨k,hk⟩ := tag_covers a b hab
      refine ⟨k,by simp,?_⟩
      have h : R (edgeTag k).1 (edgeTag k).2 := by rw [hk]; exact hr
      change (if f k then some (edgeTag k) else none)=some (a,b)
      simp [show f k=true by simp [f,h],hk]
  change adj (encode f).val i j = true ↔ _
  simp only [adj,Bool.or_eq_true,List.contains_iff_mem,H]
  constructor
  · rintro (⟨_,h⟩|⟨_,h⟩)
    · exact h
    · exact (sym _ _).mp h
  · intro h
    rcases lt_trichotomy i j with hh|hh|hh
    · exact Or.inl ⟨hh,h⟩
    · subst j; exact (irr i h).elim
    · exact Or.inr ⟨hh,(sym _ _).mp h⟩

#print axioms adj_encode
end R39FiveShapes

