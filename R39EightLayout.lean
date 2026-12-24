module
public import R39EightTrue
@[expose] public section


namespace R39EightLayout
open R39ActualSixIndex R39EightTwoExtras
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_cross_eight_layout (u v : V)
    (A B : Fin 7 ↪ V)
    (hd : ∀ i j, A i ≠ B j)
    (hA : ∀ i j, ¬R (A i) (A j)) (hB : ∀ i j, ¬R (B i) (B j))
    (sym : ∀ x y, R x y ↔ R y x)
    (huv : R u v)
    (hAu : ∀ i, R (A i) u) (hBv : ∀ i, R (B i) v)
    (hAv : ∀ i, A i≠v) (hBu : ∀ i, B i≠u)
    (haBlack : ∀ i, ¬R v (A i)) (hbBlack : ∀ i, ¬R u (B i))
    (hcap : ∀ a b, a≠b → ¬R a b →
      (Finset.univ.filter (fun z => R a z ∧ R b z)).card≤3)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (hmu : ((((Finset.univ.map A) ×ˢ (Finset.univ.map B)).filter
      (fun p => R p.1 p.2))).card=8) :
    ∃ f g : Slot ↪ V,
      (∀ y, y ∈ Finset.univ.map A ↔ ∃ i, f i=y) ∧
      (∀ y, y ∈ Finset.univ.map B ↔ ∃ i, g i=y) ∧
      let C := Finset.univ.filter (fun p : Slot × Slot => R (f p.1) (g p.2))
      ∃ a b k, a≠b ∧ a∉R39LowClassification.matchingSix ∧
        b∉R39LowClassification.matchingSix ∧
        C=insert a (insert b R39LowClassification.matchingSix) ∧ TwoDescription a b k := by
  classical
  obtain ⟨L,K,hLK⟩ := R39SixHall.actual_exists_six_matching R A B hd hA hB sym h9
  let a := L.trans A
  let b := K.trans B
  have hmA (i : Fin 6) : a i∈Finset.univ.map A :=
    Finset.mem_map.mpr ⟨L i,Finset.mem_univ _,rfl⟩
  have hmB (i : Fin 6) : b i∈Finset.univ.map B :=
    Finset.mem_map.mpr ⟨K i,Finset.mem_univ _,rfl⟩
  obtain ⟨x,_,hx,ha⟩ := R39LowClassification.actual_unmatched_singleton (Finset.univ.map A) a (by simp) hmA
  obtain ⟨y,_,hy,hb⟩ := R39LowClassification.actual_unmatched_singleton (Finset.univ.map B) b (by simp) hmB
  let f := indexSide a x hx
  let g := indexSide b y hy
  have hf := indexed_side_exact (Finset.univ.map A) a x hx ha
  have hg := indexed_side_exact (Finset.univ.map B) b y hy hb
  refine ⟨f,g,hf,hg,?_⟩
  let C := Finset.univ.filter (fun p : Slot × Slot => R (f p.1) (g p.2))
  have he := congrArg Finset.card (indexed_exact_edges R _ _ f g hf hg)
  rw [Finset.card_map] at he
  change C.card = _ at he
  have hsub : R39LowClassification.matchingSix⊆C := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hLK i⟩
  have fa (i : Slot) : ∃ k, A k=f i := by
    obtain ⟨k,_,he⟩ := Finset.mem_map.mp ((hf (f i)).mpr ⟨i,rfl⟩)
    exact ⟨k,he⟩
  have gb (i : Slot) : ∃ k, B k=g i := by
    obtain ⟨k,_,he⟩ := Finset.mem_map.mp ((hg (g i)).mpr ⟨i,rfl⟩)
    exact ⟨k,he⟩
  have hFu (i : Slot) : R (f i) u := by obtain ⟨k,h⟩ := fa i; exact h ▸ hAu k
  have hGv (i : Slot) : R (g i) v := by obtain ⟨k,h⟩ := gb i; exact h ▸ hBv k
  have hFv (i : Slot) : f i≠v := by obtain ⟨k,h⟩ := fa i; exact h ▸ hAv k
  have hGu (i : Slot) : g i≠u := by obtain ⟨k,h⟩ := gb i; exact h ▸ hBu k
  have hBF (i : Slot) : ¬R v (f i) := by obtain ⟨k,h⟩ := fa i; exact h ▸ haBlack k
  have hBG (i : Slot) : ¬R u (g i) := by obtain ⟨k,h⟩ := gb i; exact h ▸ hbBlack k
  obtain ⟨hr,hc⟩ := R39EightTrue.indexed_row_cap R u v f g sym ((sym _ _).mp huv) huv
    hFu hGv hFv hGu hBF hBG hcap
  exact eight_indexed_shape_description C hsub (he.trans hmu) hr hc

#print axioms actual_cross_eight_layout
end R39EightLayout
