module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section

open scoped BigOperators
namespace R39RootBudget
variable {V : Type} [Fintype V] [DecidableEq V]
variable (R : V → V → Prop) [DecidableRel R]
/-- Sum of common-neighbor labels over the actual black neighborhood. -/
theorem actual_root_label_sum (a : V)
    (sym : ∀ x y, R x y ↔ R y x)
    (irr : ∀ x, ¬ R x x)
    (tri : ∀ x y z, R x y → R y z → ¬ R z x)
    (reg : ∀ x, (Finset.univ.filter (R x)).card = 8) :
    (∑ x ∈ Finset.univ.filter (fun x => x ≠ a ∧ ¬ R a x),
      (Finset.univ.filter (fun p => R a p ∧ R p x)).card) = 56 := by
  let A := Finset.univ.filter (R a)
  let F := Finset.univ.filter (fun x => x ≠ a ∧ ¬ R a x)
  change (∑ x ∈ F, (Finset.univ.filter (fun p => R a p ∧ R p x)).card) = 56
  have row (x : V) :
      (Finset.univ.filter (fun p => R a p ∧ R p x)).card =
        ∑ p ∈ A, if R p x then 1 else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const]
    simp [A, Finset.filter_filter]
  simp_rw [row]
  rw [Finset.sum_comm]
  have col (p : V) (hp : p ∈ A) : (∑ x ∈ F, if R p x then 1 else 0) = 7 := by
    have hap : R a p := (Finset.mem_filter.mp hp).2
    have hpa : R p a := (sym _ _).mp hap
    have hh : insert a (F.filter (R p)) = Finset.univ.filter (R p) := by
      ext x
      simp only [F, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨_, hx⟩)
        · exact hpa
        · exact hx
      · intro hx
        by_cases hxa : x = a
        · exact Or.inl hxa
        · exact Or.inr ⟨⟨hxa, fun hax => tri a p x hap hx ((sym _ _).mp hax)⟩, hx⟩
    have hn : a ∉ F.filter (R p) := by simp [F]
    have hc : (insert a (F.filter (R p))).card = (Finset.univ.filter (R p)).card := congrArg Finset.card hh
    rw [Finset.card_insert_of_notMem hn, reg p] at hc
    rw [← Finset.sum_filter, Finset.sum_const]
    simp only [Nat.nsmul_eq_mul, Nat.mul_one]

    exact Nat.add_right_cancel (hc.trans (rfl : 8 = 7 + 1))
  rw [Finset.sum_congr rfl col, Finset.sum_const]
  simp [A, reg]
end R39RootBudget
#print axioms R39RootBudget.actual_root_label_sum






namespace R39RootBudget
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V]
variable (R : V → V → Prop) [DecidableRel R]
theorem actual_root_label_sum_subtype (a : V)
    (sym : ∀ x y, R x y ↔ R y x)
    (irr : ∀ x, ¬ R x x)
    (tri : ∀ x y z, R x y → R y z → ¬ R z x)
    (reg : ∀ x, (Finset.univ.filter (R x)).card = 8) :
    (∑ x : {x : V // x ≠ a ∧ ¬ R a x},
      (Finset.univ.filter (fun p => R a p ∧ R p x.val)).card) = 56 := by
  classical
  let F := Finset.univ.filter (fun x => x ≠ a ∧ ¬ R a x)
  calc
    _ = ∑ x ∈ F, (Finset.univ.filter (fun p => R a p ∧ R p x)).card :=
      (Finset.sum_subtype (p := fun x => x ≠ a ∧ ¬ R a x) F
        (by simp [F]) (fun x => (Finset.univ.filter (fun p => R a p ∧ R p x)).card)).symm
    _ = 56 := actual_root_label_sum R a sym irr tri reg
end R39RootBudget
#print axioms R39RootBudget.actual_root_label_sum_subtype