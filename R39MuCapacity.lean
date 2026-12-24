module
public import R39MatchingActual
public import R39SmallShapes
@[expose] public section


namespace R39MuCapacity
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (R : V → V → Prop) [DecidableRel R]

theorem outside_cap_of_forced_neighbors (W : Finset V) (x : V)
    (F : Finset V) (hF : Disjoint F W) (hr : ∀ y∈F, R x y)
    (sym : ∀ a b, R a b ↔ R b a)
    (h8 : (Finset.univ.filter (R x)).card=8) :
    (W.filter (fun w => R w x)).card + F.card ≤ 8 := by
  let Q := W.filter (fun w => R w x)
  have hd : Disjoint F Q := hF.mono_right (Finset.filter_subset _ _)
  have hs : F∪Q ⊆ Finset.univ.filter (R x) := by
    intro y hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hy with h|h
    · exact hr y h
    · exact (sym _ _).mp (Finset.mem_filter.mp h).2
  have h := Finset.card_le_card hs
  rw [Finset.card_union_of_disjoint hd,h8] at h
  change Q.card + F.card ≤ 8
  omega

theorem root_neighbor_seven_cap (W : Finset V) (x a : V)
    (ha : a∉W) (hr : R x a) (sym : ∀ a b, R a b ↔ R b a)
    (h8 : (Finset.univ.filter (R x)).card=8) :
    (W.filter (fun w => R w x)).card≤7 := by
  have hd : Disjoint ({a} : Finset V) W := by simpa using ha
  have H := outside_cap_of_forced_neighbors R W x {a} hd (by simpa) sym h8
  rw [Finset.card_singleton] at H
  omega

theorem root_and_matched_neighbor_six_cap (W : Finset V) (x a b : V)
    (ha : a∉W) (hb : b∉W) (hab : a≠b) (hra : R x a) (hrb : R x b)
    (sym : ∀ a b, R a b ↔ R b a) (h8 : (Finset.univ.filter (R x)).card=8) :
    (W.filter (fun w => R w x)).card≤6 := by
  have hd : Disjoint ({a,b} : Finset V) W := by simp [ha,hb]
  have H := outside_cap_of_forced_neighbors R W x {a,b} hd (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact hra
    · exact hrb) sym h8
  rw [Finset.card_pair hab] at H
  omega

#print axioms root_neighbor_seven_cap
#print axioms root_and_matched_neighbor_six_cap
end R39MuCapacity
