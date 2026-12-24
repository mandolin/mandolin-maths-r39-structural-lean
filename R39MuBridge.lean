module
public import R39SixHall
public import R39ActualSixIndex
public import R39LowClassification
@[expose] public section


namespace R39MuBridge
open R39ActualSixIndex R39LowClassification
variable {V : Type*} [DecidableEq V]
variable (R : V → V → Prop) [DecidableRel R]

/-- The exact Option slots cover each true side, and the indexed cross-edge
relation has precisely one of the actual four low-edge forms. -/
theorem actual_cross_at_most_seven_layout
    (A B : Fin 7 ↪ V)
    (hd : ∀ i j, A i ≠ B j)
    (hA : ∀ i j, ¬R (A i) (A j)) (hB : ∀ i j, ¬R (B i) (B j))
    (sym : ∀ x y, R x y ↔ R y x)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (hmu : ((((Finset.univ.map A) ×ˢ (Finset.univ.map B)).filter
      (fun p => R p.1 p.2))).card≤7) :
    ∃ f g : R39ActualSixIndex.Slot ↪ V,
      (∀ y, y ∈ Finset.univ.map A ↔ ∃ i, f i=y) ∧
      (∀ y, y ∈ Finset.univ.map B ↔ ∃ i, g i=y) ∧
      let C := Finset.univ.filter (fun p : R39ActualSixIndex.Slot × R39ActualSixIndex.Slot =>
        R (f p.1) (g p.2))
      C=matchingSix ∨ C=insert (none,none) matchingSix ∨
      (∃ i : Fin 6, C=insert (none,some i) matchingSix) ∨
      (∃ i : Fin 6, C=insert (some i,none) matchingSix) ∨
      (∃ i j : Fin 6, i≠j ∧ C=insert (some i,some j) matchingSix) := by
  classical
  obtain ⟨L,K,hLK⟩ := R39SixHall.actual_exists_six_matching R A B hd hA hB sym h9
  let a := L.trans A
  let b := K.trans B
  have hmA (i : Fin 6) : a i∈Finset.univ.map A :=
    Finset.mem_map.mpr ⟨L i,Finset.mem_univ _,rfl⟩
  have hmB (i : Fin 6) : b i∈Finset.univ.map B :=
    Finset.mem_map.mpr ⟨K i,Finset.mem_univ _,rfl⟩
  obtain ⟨x,_,hx,ha⟩ := actual_unmatched_singleton (Finset.univ.map A) a (by simp) hmA
  obtain ⟨y,_,hy,hb⟩ := actual_unmatched_singleton (Finset.univ.map B) b (by simp) hmB
  let f := indexSide a x hx
  let g := indexSide b y hy
  have hf := indexed_side_exact (Finset.univ.map A) a x hx ha
  have hg := indexed_side_exact (Finset.univ.map B) b y hy hb
  refine ⟨f,g,hf,hg,?_⟩
  let C := Finset.univ.filter (fun p : R39ActualSixIndex.Slot × R39ActualSixIndex.Slot =>
    R (f p.1) (g p.2))
  have he := congrArg Finset.card (indexed_exact_edges R _ _ f g hf hg)
  rw [Finset.card_map] at he
  change C.card = _ at he
  have hsub : matchingSix⊆C := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hLK i⟩
  exact actual_classify_indexed_at_most_seven C hsub (he.trans_le hmu)

#print axioms actual_cross_at_most_seven_layout
end R39MuBridge
