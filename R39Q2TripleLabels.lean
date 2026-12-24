module
public import R39Q2ActualTripleNames
public import R39Q1TripleRow
@[expose] public section

namespace R39DoubleLedger
open R39StarTop R39P56Tags R39P56Support R39P56Root R39SelectedRoot
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_q2_triple_hits_special (u v : V) (C : ActualP6Capacity R u v)
    (hT : ∀ x∈block R u C.z v, ∀ y∈block R u C.z v, ¬R x y)
    (x : V) (hx : x∈resid R u C.z) (hx3 : (tag R (left R u v) x).card=3) :
    C.E (none,false)∈tag R (left R u v) x ∨
    C.E (some C.k,false)∈tag R (left R u v) x ∨
    C.E (some C.j,false)∈tag R (left R u v) x := by
  let P := left R u v
  let T := block R u C.z v
  have hsub : T⊆resid R u C.z := Finset.filter_subset _ _
  by_contra H
  apply actual_triple_not_all_T_single_targets R C.setup T hsub hT x hx hx3
  intro a ha
  have hp : a∈P := (Finset.mem_filter.mp ha).1
  obtain ⟨i,rfl⟩ := (C.left a).mp hp
  cases i with
  | none => exact (H (Or.inl ha)).elim
  | some i =>
    have neJ : i≠C.j := fun E => H (Or.inr (Or.inr (E ▸ ha)))
    have neK : i≠C.k := fun E => H (Or.inr (Or.inl (E ▸ ha)))
    exact ⟨C.E (some i,true),(C.T _).mpr ⟨i,rfl⟩,C.singles i neJ neK⟩

theorem actual_q2_named_triple_targets (u v : V) (C : ActualP6Capacity R u v)
    (hT : ∀ x∈block R u C.z v, ∀ y∈block R u C.z v, ¬R x y)
    (x : V) (hx : x∈resid R u C.z) (hx3 : (tag R (left R u v) x).card=3) :
    (R x (C.E (some C.k,true)) → C.E (none,false)∈tag R (left R u v) x) ∧
    (R x (C.E (some C.j,true)) → C.E (none,false)∉tag R (left R u v) x →
      C.E (some C.k,false)∈tag R (left R u v) x) := by
  let P := left R u v
  have S := C.setup
  have h := actual_q2_triple_hits_special R u v C hT x hx hx3
  have ex (y a : V) (ra : R x y) (ha : a∈tag R P y) : a∉tag R P x :=
    fun H => shared_tag_black R P x y a S.sym S.tri H ha ra
  constructor
  · intro ra
    have j := ex (C.E (some C.k,true)) (C.E (some C.j,false)) ra (by
      change _∈tag R (side R u v) (C.E (some C.k,true))
      rw [C.double2]; simp)
    have k := ex (C.E (some C.k,true)) (C.E (some C.k,false)) ra (by
      change _∈tag R (side R u v) (C.E (some C.k,true))
      rw [C.double2]; simp)
    exact h.elim id (fun H => (H.elim k j).elim)
  · intro ra noT
    have j := ex (C.E (some C.j,true)) (C.E (some C.j,false)) ra (by
      change _∈tag R (side R u v) (C.E (some C.j,true))
      rw [C.double1]; simp)
    exact h.elim (fun H => (noT H).elim) (fun H => H.elim id (fun H => (j H).elim))

#print axioms actual_q2_named_triple_targets
end R39DoubleLedger

