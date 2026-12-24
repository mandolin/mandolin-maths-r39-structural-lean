module
public import R39MatchingActual
@[expose] public section


namespace R39LowClassification
variable {E V : Type*} [DecidableEq E] [DecidableEq V]

/-- Exact edge-set entry: a six matching in an at-most-seven-edge
actual skeleton exhausts the skeleton except possibly one edge. -/
theorem actual_at_most_one_extra (M S : Finset E)
    (hMS : M⊆S) (hM : M.card=6) (hS : S.card≤7) :
    S=M ∨ ∃ x∈S, x∉M ∧ S=insert x M := by
  classical
  by_cases h : S=M
  · exact Or.inl h
  · right
    have hd : 0 < (S\M).card := by
      by_contra! hn
      have he : S\M = ∅ := Finset.card_eq_zero.mp (by omega)
      exact h (Finset.Subset.antisymm
        (by intro x hx; by_contra hxm; have hh := Finset.mem_sdiff.mpr ⟨hx,hxm⟩; simp [he] at hh)
        hMS)
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hd
    obtain ⟨hxS,hxM⟩ := Finset.mem_sdiff.mp hx
    refine ⟨x,hxS,hxM,?_⟩
    have hi : insert x M ⊆ S := Finset.insert_subset hxS hMS
    have hc : (insert x M).card = 7 := by rw [Finset.card_insert_of_notMem hxM,hM]
    exact (Finset.eq_of_subset_of_card_le hi (by omega)).symm

theorem actual_unmatched_singleton (Side : Finset V) (m : Fin 6 ↪ V)
    (h7 : Side.card=7) (hm : ∀ i, m i ∈ Side) :
    ∃ x∈Side, (∀ i, m i≠x) ∧ Side = insert x (Finset.univ.map m) := by
  let T : Finset V := Finset.univ.map m
  have hTS : T⊆Side := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    exact hm i
  have ht : T.card=6 := by simp [T]
  obtain h|⟨x,hx,hn,he⟩ := actual_at_most_one_extra T Side hTS ht h7.le
  · rw [h] at h7
    omega
  · refine ⟨x,hx,fun i hi => hn (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩),he⟩

#print axioms actual_at_most_one_extra
#print axioms actual_unmatched_singleton
end R39LowClassification
namespace R39LowClassification
abbrev Slot := Option (Fin 6)
def matchingSix : Finset (Slot × Slot) :=
  Finset.univ.map ⟨fun i : Fin 6 => (some i,some i), fun _ _ h =>
    Option.some.inj (congrArg Prod.fst h)⟩

theorem actual_classify_indexed_at_most_seven (S : Finset (Slot × Slot))
    (hM : matchingSix⊆S) (h7 : S.card≤7) :
    S=matchingSix ∨ S=insert (none,none) matchingSix ∨
      (∃ i : Fin 6, S=insert (none,some i) matchingSix) ∨
      (∃ i : Fin 6, S=insert (some i,none) matchingSix) ∨
      (∃ i j : Fin 6, i≠j ∧ S=insert (some i,some j) matchingSix) := by
  have h6 : matchingSix.card=6 := by simp [matchingSix]
  obtain h|⟨⟨a,b⟩,_,hm,h⟩ := actual_at_most_one_extra matchingSix S hM h6 h7
  · exact Or.inl h
  cases a with
  | none =>
    cases b with
    | none => exact Or.inr (Or.inl h)
    | some i => exact Or.inr (Or.inr (Or.inl ⟨i,h⟩))
  | some i =>
    cases b with
    | none => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i,h⟩)))
    | some j =>
      have hn : i≠j := by
        rintro rfl
        apply hm
        exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i,j,hn,h⟩)))

#print axioms actual_classify_indexed_at_most_seven
end R39LowClassification
