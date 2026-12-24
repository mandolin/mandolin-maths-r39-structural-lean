module
public import R39P6CapacityParts
@[expose] public section


namespace R39DoubleLedger
open R39P56Tags R39P56Support R39P56Root R39P56Singleton R39SelectedRoot
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

/-- The four leaf vertices are the actual block filtered by their true singleton tag. -/
def q2Leaves (u z v : V) : Finset V :=
  (block R u z v).filter (fun x => (tag R (left R u v) x).card=1)

theorem actual_p6_q2_roster (u v : V) (C : ActualP6Capacity R u v)
    (hq : (qSet R u C.z v).card=2) :
    ∃ r s : V, r≠s ∧ qSet R u C.z v={r,s} ∧
      (q2Leaves R u C.z v).card=4 ∧
      r∉q2Leaves R u C.z v ∧ s∉q2Leaves R u C.z v ∧
      (∀ x∈resid R u C.z, (tag R (left R u v) x).card=1 →
        x=r ∨ x=s ∨ x∈q2Leaves R u C.z v) := by
  obtain ⟨r,s,hn,h⟩ := Finset.card_eq_two.mp hq
  have non (x : V) (hx : x∈qSet R u C.z v) : x∉q2Leaves R u C.z v := by
    intro H
    exact (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp (Finset.mem_filter.mp H).1).2
  have rQ : r∈qSet R u C.z v := by rw [h]; simp
  have sQ : s∈qSet R u C.z v := by rw [h]; simp
  refine ⟨r,s,hn,h,actual_capacity_T_four R u v C,non r rQ,non s sQ,?_⟩
  intro x hx ht
  by_cases hv : R v x
  · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hx,hv⟩,ht⟩))
  · have H : x∈qSet R u C.z v := Finset.mem_filter.mpr ⟨hx,hv,ht⟩
    rw [h,Finset.mem_insert,Finset.mem_singleton] at H
    exact H.elim Or.inl (fun E => Or.inr (Or.inl E))

/-- An actual H-edge has either both centers or exactly one center and one true leaf. -/
theorem actual_q2_aux_location (u z v r s x y p q : V)
    (S : Setup R (left R u v) (resid R u z) z)
    (hT : ∀ x∈block R u z v, ∀ y∈block R u z v, ¬R x y)
    (hq : qSet R u z v={r,s}) (hx : x∈resid R u z) (hy : y∈resid R u z)
    (hpq : p≠q) (tx : tag R (left R u v) x={p}) (ty : tag R (left R u v) y={q})
    (hd : HasDouble R (left R u v) (resid R u z) p q) :
    (x=r ∧ y=s) ∨ (x=s ∧ y=r) ∨
      ((x=r ∨ x=s) ∧ y∈q2Leaves R u z v) ∨
      ((y=r ∨ y=s) ∧ x∈q2Leaves R u z v) := by
  have hred := actual_H_edge_red R S x y p q hx hy hpq tx ty hd
  have loc (x : V) (hx : x∈resid R u z) (hh : (tag R (left R u v) x).card=1) :
      x=r ∨ x=s ∨ x∈q2Leaves R u z v := by
    by_cases hv : R v x
    · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hx,hv⟩,hh⟩))
    · have H : x∈qSet R u z v := Finset.mem_filter.mpr ⟨hx,hv,hh⟩
      rw [hq,Finset.mem_insert,Finset.mem_singleton] at H
      exact H.elim Or.inl (fun E => Or.inr (Or.inl E))
  have X := loc x hx (by simp [tx])
  have Y := loc y hy (by simp [ty])
  have noeq : x≠y := fun E => S.irr x (E.symm ▸ hred)
  have blk : ¬(x∈q2Leaves R u z v ∧ y∈q2Leaves R u z v) :=
    fun H => hT x (Finset.mem_filter.mp H.1).1 y (Finset.mem_filter.mp H.2).1 hred
  rcases X with e|e|e <;> rcases Y with f|f|f <;> by_cases h : x=y <;> grind

#print axioms actual_p6_q2_roster
#print axioms actual_q2_aux_location
end R39DoubleLedger

