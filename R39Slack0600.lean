module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Nat.Defs
@[expose] public section


open scoped BigOperators
namespace R39RootBudget

variable {V : Type} [Fintype V] (R : V → V → Prop) [DecidableRel R]
variable (l : V → ℕ)

def layerEdges (j : ℕ) (x : V) : ℕ :=
  (Finset.univ.filter (fun y : V => R y x ∧ l y = j)).card

/-- A double count on the actual red incidences of the root-black graph.
Here V is its vertex subtype, and l is the common-red-neighbour label. -/
theorem layer_edges_total (j k : ℕ)
    (sym : ∀ a b, R a b ↔ R b a)
    (degree : ∀ y : V, l y = j →
      (Finset.univ.filter (fun x : V => R x y)).card = k) :
    (∑ x : V, layerEdges R l j x) =
      (Finset.univ.filter (fun y : V => l y = j)).card * k := by
  classical
  have row (x : V) : layerEdges R l j x =
      ∑ y : V, if R y x ∧ l y = j then 1 else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const]
    simp [layerEdges]
  simp_rw [row]
  rw [Finset.sum_comm]
  have col (y : V) : (∑ x : V, if R y x ∧ l y = j then 1 else 0) =
      if l y = j then k else 0 := by
    by_cases hy : l y = j
    · simp only [hy, and_true, if_true]
      rw [← Finset.sum_filter, Finset.sum_const]
      simp only [Nat.nsmul_eq_mul, Nat.mul_one]
      simpa only [sym y] using degree y hy
    · simp [hy]
  simp_rw [col]
  rw [← Finset.sum_filter, Finset.sum_const]
  simp [Nat.nsmul_eq_mul]

end R39RootBudget
#print axioms R39RootBudget.layer_edges_total



namespace R39RootBudget
variable {V : Type} [Fintype V] (R : V → V → Prop) [DecidableRel R]
variable (l : V → ℕ)
def layerCard (j : ℕ) : ℕ := (Finset.univ.filter (fun x : V => l x = j)).card

theorem root_histogram
    (range : ∀ x, l x = 1 ∨ l x = 2 ∨ l x = 3)
    (h27 : Fintype.card V = 27) (h56 : ∑ x, l x = 56)
    (h4 : layerCard l 1 = 4) :
    layerCard l 2 = 17 ∧ layerCard l 3 = 6 := by
  have hcard (x : V) : (1 : ℕ) =
      (if l x = 1 then 1 else 0) + (if l x = 2 then 1 else 0) +
        (if l x = 3 then 1 else 0) := by
    rcases range x with hr | hr | hr <;> simp [hr]
  have hweight (x : V) : l x =
      (if l x = 1 then 1 else 0) + (if l x = 2 then 2 else 0) +
        (if l x = 3 then 3 else 0) := by
    rcases range x with hr | hr | hr <;> simp [hr]
  have hcs := Finset.sum_congr (rfl : (Finset.univ : Finset V) = Finset.univ)
    (fun x _ => hcard x)
  have hws := Finset.sum_congr (rfl : (Finset.univ : Finset V) = Finset.univ)
    (fun x _ => hweight x)
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
    Finset.card_univ, Nat.nsmul_eq_mul, Nat.mul_one, h27] at hcs
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
    Nat.nsmul_eq_mul, Nat.mul_one, h56] at hws
  change 27 = layerCard l 1 + layerCard l 2 + layerCard l 3 at hcs
  change 56 = layerCard l 1 + layerCard l 2 * 2 + layerCard l 3 * 3 at hws
  omega

/-- On the actual root-black graph, a saturated four-singleton root and
the low-order inequalities force every row to have zero excess. -/
theorem actual_root_saturation
    (sym : ∀ a b, R a b ↔ R b a)
    (range : ∀ x, l x = 1 ∨ l x = 2 ∨ l x = 3)
    (h27 : Fintype.card V = 27) (h56 : ∑ x, l x = 56)
    (degree : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card + l x = 8)
    (lower : ∀ x, layerEdges R l 1 x + l x ≤ layerEdges R l 3 x + 2)
    (h4 : layerCard l 1 = 4) :
    layerCard l 2 = 17 ∧ layerCard l 3 = 6 ∧
      ∀ x, layerEdges R l 3 x + 2 = layerEdges R l 1 x + l x := by
  obtain ⟨h2,h3⟩ := root_histogram l range h27 h56 h4
  refine ⟨h2,h3,?_⟩
  have hOne := layer_edges_total R l 1 7 sym (fun x hx => by have hd := degree x; omega)
  have hThree := layer_edges_total R l 3 5 sym (fun x hx => by have hd := degree x; omega)
  change (∑ x : V, layerEdges R l 1 x) = layerCard l 1 * 7 at hOne
  change (∑ x : V, layerEdges R l 3 x) = layerCard l 3 * 5 at hThree
  let excess (x : V) := layerEdges R l 3 x + 2 - (layerEdges R l 1 x + l x)
  have heq (x : V) : layerEdges R l 1 x + l x + excess x =
      layerEdges R l 3 x + 2 := Nat.add_sub_of_le (lower x)
  have he := Finset.sum_congr (rfl : (Finset.univ : Finset V) = Finset.univ)
    (fun x _ => heq x)
  simp_rw [Finset.sum_add_distrib] at he
  simp only [hOne, h4, h56, hThree, h3, Finset.sum_const, Finset.card_univ,
    Nat.nsmul_eq_mul, h27] at he
  have hz : (∑ x : V, excess x) = 0 := by omega
  intro x
  have hx : excess x ≤ ∑ y : V, excess y :=
    Finset.single_le_sum (fun y _ => Nat.zero_le (excess y)) (Finset.mem_univ x)
  have hpoint := heq x
  omega
end R39RootBudget
#print axioms R39RootBudget.root_histogram
#print axioms R39RootBudget.actual_root_saturation




namespace R39RootBudget
variable {V : Type} [Fintype V] (R : V → V → Prop) [DecidableRel R]
variable (l : V → ℕ)

/-- The sum of three actual row-layer counts is the full row degree. -/
theorem actual_row_layer_partition
    (range : ∀ x, l x = 1 ∨ l x = 2 ∨ l x = 3) (x : V) :
    layerEdges R l 1 x + layerEdges R l 2 x + layerEdges R l 3 x =
      (Finset.univ.filter (fun y : V => R y x)).card := by
  classical
  have hs (j : ℕ) : layerEdges R l j x =
      ∑ y : V, if R y x ∧ l y = j then 1 else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const]
    simp [layerEdges]
  have hDegree : (Finset.univ.filter (fun y : V => R y x)).card =
      ∑ y : V, if R y x then 1 else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const]
    simp
  rw [hDegree]
  simp_rw [hs, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : R y x
  · rcases range y with h | h | h <;> simp [hy, h]
  · simp [hy]

/-- Exact deletion census and low-order subgraph bounds give the actual
row inequality consumed by the saturation lemma, without integer truncation. -/
theorem actual_row_nonnegative
    (range : ∀ x, l x = 1 ∨ l x = 2 ∨ l x = 3)
    (degree : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card + l x = 8)
    (remain : V → ℕ)
    (census : ∀ x, remain x + 7 * layerEdges R l 1 x +
       6 * layerEdges R l 2 x + 5 * layerEdges R l 3 x = 80)
    (bound19 : ∀ x, l x = 1 → 37 ≤ remain x)
    (bound20 : ∀ x, l x = 2 → 44 ≤ remain x)
    (bound21 : ∀ x, l x = 3 → 51 ≤ remain x) :
    ∀ x, layerEdges R l 1 x + l x ≤ layerEdges R l 3 x + 2 := by
  intro x
  have hp := actual_row_layer_partition R l range x
  have hd := degree x
  have hc := census x
  rcases range x with h | h | h
  · have hb := bound19 x h
    omega
  · have hb := bound20 x h
    omega
  · have hb := bound21 x h
    omega

end R39RootBudget
#print axioms R39RootBudget.actual_row_layer_partition
#print axioms R39RootBudget.actual_row_nonnegative



namespace R39RootBudget
variable {V : Type} [Fintype V] [DecidableEq V]
variable (R : V → V → Prop) [DecidableRel R]

theorem triangle_free_deletion_directed (x : V)
    (sym : ∀ a b, R a b ↔ R b a)
    (noTriangle : ∀ a b, R a b → R a x → R b x → False) :
    (∑ a : V, ∑ b : V, if R a b ∧ (a ≠ x ∧ ¬ R a x) ∧ (b ≠ x ∧ ¬ R b x) then 1 else 0) +
      2 * (∑ a : V, ∑ b : V, if R a b ∧ R a x then 1 else 0) =
      ∑ a : V, ∑ b : V, if R a b then 1 else 0 := by
  have hpoint (a b : V) :
      (if R a b ∧ (a ≠ x ∧ ¬ R a x) ∧ (b ≠ x ∧ ¬ R b x) then 1 else 0 : ℕ) +
      (if R a b ∧ R a x then 1 else 0) + (if R b a ∧ R b x then 1 else 0) =
      if R a b then 1 else 0 := by
    by_cases hr : R a b
    · have hrs : R b a := (sym a b).mp hr
      by_cases ha : R a x
      · have hb : ¬ R b x := fun h => noTriangle a b hr ha h
        simp [hr, hrs, ha, hb]
      · by_cases hb : R b x
        · simp [hr, hrs, ha, hb]
        · have hax : a ≠ x := by
            intro h
            subst a
            exact hb hrs
          have hbx : b ≠ x := by
            intro h
            subst b
            exact ha hr
          simp [hr, hrs, ha, hb, hax, hbx]
    · have hrs : ¬ R b a := fun h => hr ((sym a b).mpr h)
      simp [hr, hrs]
  have hh := Finset.sum_congr (rfl : (Finset.univ : Finset V) = Finset.univ)
    (fun a _ => Finset.sum_congr (rfl : (Finset.univ : Finset V) = Finset.univ)
       (fun b _ => hpoint a b))
  simp only [Finset.sum_add_distrib] at hh
  rw [Finset.sum_comm (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset V))
      (f := fun a b => if R b a ∧ R b x then (1 : ℕ) else 0)] at hh
  omega

end R39RootBudget
#print axioms R39RootBudget.triangle_free_deletion_directed

namespace R39RootBudget
variable {V : Type} [Fintype V] [DecidableEq V]
variable (R : V → V → Prop) [DecidableRel R]
variable (l : V → ℕ)

theorem actual_weighted_neighbor_degree (x : V)
    (range : ∀ x, l x = 1 ∨ l x = 2 ∨ l x = 3)
    (degree : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card + l x = 8)
    (sym : ∀ a b, R a b ↔ R b a) :
    (∑ a : V, ∑ b : V, if R a b ∧ R a x then 1 else 0) =
    7 * layerEdges R l 1 x + 6 * layerEdges R l 2 x + 5 * layerEdges R l 3 x := by
  have hj (j k : ℕ) :
      k * layerEdges R l j x = ∑ a : V, if R a x ∧ l a = j then k else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const]
    simpa [layerEdges, Nat.nsmul_eq_mul, Nat.mul_comm]
  rw [hj, hj, hj, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : R a x
  · have hd := degree a
    have hn : (∑ b : V, if R a b ∧ R a x then (1 : ℕ) else 0) =
      (Finset.univ.filter (fun b : V => R b a)).card := by
      simp only [ha, and_true, sym a]
      rw [← Finset.sum_filter, Finset.sum_const]
      simp
    rw [hn]
    rcases range a with h | h | h <;> (simp [ha, h]; omega)
  · simp [ha]

theorem actual_edge_deletion_census (x : V) (remain : ℕ)
    (sym : ∀ a b, R a b ↔ R b a)
    (noTriangle : ∀ a b, R a b → R a x → R b x → False)
    (range : ∀ x, l x = 1 ∨ l x = 2 ∨ l x = 3)
    (degree : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card + l x = 8)
    (whole : (∑ a : V, ∑ b : V, if R a b then (1 : ℕ) else 0) = 160)
    (rest : (∑ a : V, ∑ b : V, if R a b ∧ (a ≠ x ∧ ¬ R a x) ∧
      (b ≠ x ∧ ¬ R b x) then (1 : ℕ) else 0) = 2 * remain) :
    remain + 7 * layerEdges R l 1 x + 6 * layerEdges R l 2 x + 5 * layerEdges R l 3 x = 80 := by
  have h := triangle_free_deletion_directed R x sym noTriangle
  rw [whole, rest, actual_weighted_neighbor_degree R l x range degree sym] at h
  omega

end R39RootBudget
#print axioms R39RootBudget.actual_weighted_neighbor_degree
#print axioms R39RootBudget.actual_edge_deletion_census

namespace R39RootBudget
variable {V : Type} [Fintype V] [DecidableEq V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_retained_card (x : V) (l : ℕ)
    (irr : ¬ R x x)
    (h27 : Fintype.card V = 27)
    (degree : (Finset.univ.filter (fun y : V => R y x)).card + l = 8) :
    (Finset.univ.filter (fun y : V => y ≠ x ∧ ¬ R y x)).card = 18 + l := by
  let s : Finset V := Finset.univ.filter (fun y : V => R y x)
  have hnot : x ∉ s := by simp [s, irr]
  have hIns : Finset.univ.filter (fun y : V => y = x ∨ R y x) = insert x s := by
    ext y
    simp [s]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset V)) (fun y => y = x ∨ R y x)
  rw [hIns, Finset.card_insert_of_notMem hnot, Finset.card_univ, h27] at hsum
  have heq : (Finset.univ.filter (fun y : V => ¬ (y = x ∨ R y x))) =
      (Finset.univ.filter (fun y : V => y ≠ x ∧ ¬ R y x)) := by
    ext y
    simp only [Finset.mem_filter, not_or]
  rw [heq] at hsum
  change s.card + l = 8 at degree
  omega

end R39RootBudget
#print axioms R39RootBudget.actual_retained_card


namespace R39RootBudget
variable {V : Type} [Fintype V] [DecidableEq V]
variable (R : V → V → Prop) [DecidableRel R]
variable (l : V → ℕ)

theorem actual_directed_total
    (sym : ∀ a b, R a b ↔ R b a)
    (h27 : Fintype.card V = 27)
    (labels : (∑ x : V, l x) = 56)
    (degree : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card + l x = 8) :
    (∑ a : V, ∑ b : V, if R a b then (1 : ℕ) else 0) = 160 := by
  have hrow (a : V) :
      (∑ b : V, if R a b then (1 : ℕ) else 0) =
        (Finset.univ.filter (fun b : V => R b a)).card := by
    simp only [sym a]
    rw [← Finset.sum_filter, Finset.sum_const]
    simp
  have ht : (∑ a : V, ((∑ b : V, if R a b then (1 : ℕ) else 0) + l a)) =
      ∑ a : V, (8 : ℕ) := by
    apply Finset.sum_congr rfl
    intro a _
    rw [hrow]
    exact degree a
  rw [Finset.sum_add_distrib, labels, Finset.sum_const, Finset.card_univ, h27] at ht
  simp at ht
  omega

theorem actual_edge_deletion_from_labels (x : V) (remain : ℕ)
    (sym : ∀ a b, R a b ↔ R b a)
    (noTriangle : ∀ a b, R a b → R a x → R b x → False)
    (range : ∀ x, l x = 1 ∨ l x = 2 ∨ l x = 3)
    (degree : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card + l x = 8)
    (h27 : Fintype.card V = 27)
    (labels : (∑ x : V, l x) = 56)
    (rest : (∑ a : V, ∑ b : V, if R a b ∧ (a ≠ x ∧ ¬ R a x) ∧
      (b ≠ x ∧ ¬ R b x) then (1 : ℕ) else 0) = 2 * remain) :
    remain + 7 * layerEdges R l 1 x + 6 * layerEdges R l 2 x + 5 * layerEdges R l 3 x = 80 :=
  actual_edge_deletion_census R l x remain sym noTriangle range degree
    (actual_directed_total R l sym h27 labels degree) rest

end R39RootBudget
#print axioms R39RootBudget.actual_directed_total
#print axioms R39RootBudget.actual_edge_deletion_from_labels

open scoped BigOperators
namespace R39RootBudget
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

def retainedRedEdgeCount (x : V) : ℕ :=
  ∑ a : V, ∑ b : V, if a < b ∧ R a b ∧ (a ≠ x ∧ ¬ R a x) ∧
      (b ≠ x ∧ ¬ R b x) then 1 else 0

theorem actual_retained_directed_twice (x : V)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬ R a a) :
    (∑ a : V, ∑ b : V, if R a b ∧ (a ≠ x ∧ ¬ R a x) ∧
      (b ≠ x ∧ ¬ R b x) then (1 : ℕ) else 0) = 2 * retainedRedEdgeCount R x := by
  let P := fun a b : V => R a b ∧ (a ≠ x ∧ ¬ R a x) ∧ (b ≠ x ∧ ¬ R b x)
  let f := fun a b : V => if a < b ∧ P a b then (1 : ℕ) else 0
  have hs (a b : V) : P a b ↔ P b a := by
    constructor <;> intro h
    · exact ⟨(sym a b).mp h.1,h.2.2,h.2.1⟩
    · exact ⟨(sym a b).mpr h.1,h.2.2,h.2.1⟩
  have hp (a b : V) : (if P a b then (1 : ℕ) else 0) = f a b + f b a := by
    rcases lt_trichotomy a b with h | h | h
    · simp [f, h, not_lt_of_ge (le_of_lt h)]
    · subst b
      simp [f, P, irr a]
    · simp [f, h, not_lt_of_ge (le_of_lt h), ← hs a b]
  change (∑ a : V, ∑ b : V, if P a b then (1 : ℕ) else 0) =
    2 * (∑ a : V, ∑ b : V, f a b)
  simp only [hp, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b : V => f b a)]
  omega
end R39RootBudget
#print axioms R39RootBudget.actual_retained_directed_twice

namespace R39RootBudget
theorem actual_undirected_deletion_from_labels {V : Type} [Fintype V] [LinearOrder V]
    (R : V → V → Prop) [DecidableRel R] (l : V → ℕ) (x : V)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬ R a a)
    (noTriangle : ∀ a b, R a b → R a x → R b x → False)
    (range : ∀ x, l x = 1 ∨ l x = 2 ∨ l x = 3)
    (degree : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card + l x = 8)
    (h27 : Fintype.card V = 27)
    (labels : (∑ x : V, l x) = 56) :
    retainedRedEdgeCount R x + 7 * layerEdges R l 1 x + 6 * layerEdges R l 2 x +
      5 * layerEdges R l 3 x = 80 :=
  actual_edge_deletion_from_labels R l x (retainedRedEdgeCount R x) sym noTriangle
    range degree h27 labels (actual_retained_directed_twice R x sym irr)
end R39RootBudget
#print axioms R39RootBudget.actual_undirected_deletion_from_labels
namespace R39RootBudget
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

def retainedPred (x y : V) : Prop := y ≠ x ∧ ¬ R y x
instance (x : V) : DecidablePred (retainedPred R x) := fun y => by
  unfold retainedPred
  infer_instance

theorem retained_independent7_inherits (x : V)
    (h : ∀ f : Fin 7 ↪ V, ∃ i j, i ≠ j ∧ R (f i) (f j))
    (f : Fin 7 ↪ {y : V // retainedPred R x y}) :
    ∃ i j, i ≠ j ∧ R (f i).val (f j).val := by
  let e : {y : V // retainedPred R x y} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  exact h (f.trans e)

theorem retained_lower_bound_actual (x : V) (l : ℕ)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬ R a a)
    (noTriangle : ∀ a b c, R a b → R b c → ¬ R c a)
    (ind7 : ∀ f : Fin 7 ↪ V, ∃ i j, i ≠ j ∧ R (f i) (f j))
    (h27 : Fintype.card V = 27)
    (degree : (Finset.univ.filter (fun y : V => R y x)).card + l = 8)
    (bound : ∀ (S : Finset V), S.card = 18 + l →
      (∀ f : Fin 7 ↪ {y : V // y ∈ S}, ∃ i j, i ≠ j ∧ R (f i).val (f j).val) →
      (∀ a b c : {y : V // y ∈ S}, R a.val b.val → R b.val c.val → ¬ R c.val a.val) →
      30 + 7*l ≤ ∑ a ∈ S, ∑ b ∈ S, if a < b ∧ R a b then (1 : ℕ) else 0) :
    30 + 7*l ≤ retainedRedEdgeCount R x := by
  let S := Finset.univ.filter (fun y : V => retainedPred R x y)
  have hc : S.card = 18 + l := actual_retained_card R x l (irr x) h27 degree
  have h := bound S hc
    (fun f => ind7 (f.trans ⟨Subtype.val, Subtype.val_injective⟩))
    (fun a b c => noTriangle a.val b.val c.val)
  simp only [S, Finset.sum_filter] at h
  convert h using 1
  unfold retainedRedEdgeCount
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : retainedPred R x a
  · simp only [ha, if_true]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : retainedPred R x b
    · simp [hb, show a ≠ x ∧ ¬ R a x from ha, show b ≠ x ∧ ¬ R b x from hb]
    · simp [hb, show a ≠ x ∧ ¬ R a x from ha, show ¬ (b ≠ x ∧ ¬ R b x) from hb]
  · simp [ha, show ¬ (a ≠ x ∧ ¬ R a x) from ha]

end R39RootBudget
#print axioms R39RootBudget.retained_independent7_inherits
#print axioms R39RootBudget.retained_lower_bound_actual

namespace R39RootBudget
open scoped BigOperators
theorem actual_row_nonnegative_from_small_bounds
    {V : Type} [Fintype V] [LinearOrder V]
    (R : V → V → Prop) [DecidableRel R] (l : V → ℕ)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬ R a a)
    (tri : ∀ a b c, R a b → R b c → ¬ R c a)
    (ind7 : ∀ f : Fin 7 ↪ V, ∃ i j, i ≠ j ∧ R (f i) (f j))
    (h27 : Fintype.card V = 27)
    (labels : (∑ x : V, l x) = 56)
    (range : ∀ x, l x = 1 ∨ l x = 2 ∨ l x = 3)
    (degree : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card + l x = 8)
    (bound : ∀ k : ℕ, k = 1 ∨ k = 2 ∨ k = 3 →
      ∀ (S : Finset V), S.card = 18 + k →
      (∀ f : Fin 7 ↪ {y : V // y ∈ S}, ∃ i j, i ≠ j ∧ R (f i).val (f j).val) →
      (∀ a b c : {y : V // y ∈ S}, R a.val b.val → R b.val c.val → ¬ R c.val a.val) →
      30 + 7*k ≤ ∑ a ∈ S, ∑ b ∈ S, if a < b ∧ R a b then (1 : ℕ) else 0) :
    ∀ x, layerEdges R l 1 x + l x ≤ layerEdges R l 3 x + 2 := by
  have hb (x : V) : 30 + 7*l x ≤ retainedRedEdgeCount R x :=
    retained_lower_bound_actual R x (l x) sym irr tri ind7 h27 (degree x)
      (bound (l x) (range x))
  have census (x : V) := actual_undirected_deletion_from_labels R l x sym irr
    (fun a b hab hax hbx => tri a b x hab hbx ((sym a x).mp hax))
    range degree h27 labels
  apply actual_row_nonnegative R l range degree (retainedRedEdgeCount R) census
  all_goals
    intro x hx
    simpa [hx] using hb x
end R39RootBudget
#print axioms R39RootBudget.actual_row_nonnegative_from_small_bounds

namespace R39RootBudget
open scoped BigOperators
theorem actual_root_saturation_from_small_bounds
    {V : Type} [Fintype V] [LinearOrder V]
    (R : V → V → Prop) [DecidableRel R] (l : V → ℕ)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬ R a a)
    (tri : ∀ a b c, R a b → R b c → ¬ R c a)
    (ind7 : ∀ f : Fin 7 ↪ V, ∃ i j, i ≠ j ∧ R (f i) (f j))
    (h27 : Fintype.card V = 27)
    (labels : (∑ x : V, l x) = 56)
    (range : ∀ x, l x = 1 ∨ l x = 2 ∨ l x = 3)
    (degree : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card + l x = 8)
    (h4 : layerCard l 1 = 4)
    (bound : ∀ k : ℕ, k = 1 ∨ k = 2 ∨ k = 3 →
      ∀ (S : Finset V), S.card = 18 + k →
      (∀ f : Fin 7 ↪ {y : V // y ∈ S}, ∃ i j, i ≠ j ∧ R (f i).val (f j).val) →
      (∀ a b c : {y : V // y ∈ S}, R a.val b.val → R b.val c.val → ¬ R c.val a.val) →
      30 + 7*k ≤ ∑ a ∈ S, ∑ b ∈ S, if a < b ∧ R a b then (1 : ℕ) else 0) :
    layerCard l 2 = 17 ∧ layerCard l 3 = 6 ∧
      ∀ x, layerEdges R l 3 x + 2 = layerEdges R l 1 x + l x :=
  actual_root_saturation R l sym range h27 labels degree
    (actual_row_nonnegative_from_small_bounds R l sym irr tri ind7 h27 labels range degree bound) h4
end R39RootBudget
#print axioms R39RootBudget.actual_root_saturation_from_small_bounds

namespace R39RootBudget
open scoped BigOperators
theorem actual_root_singletons_le_four
    {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (l : V → ℕ)
    (sym : ∀ a b, R a b ↔ R b a)
    (range : ∀ x, l x = 1 ∨ l x = 2 ∨ l x = 3)
    (h27 : Fintype.card V = 27) (h56 : ∑ x, l x = 56)
    (degree : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card + l x = 8)
    (lower : ∀ x, layerEdges R l 1 x + l x ≤ layerEdges R l 3 x + 2) :
    layerCard l 1 ≤ 4 := by
  have hcard (x : V) : (1 : ℕ) =
      (if l x = 1 then 1 else 0) + (if l x = 2 then 1 else 0) +
        (if l x = 3 then 1 else 0) := by
    rcases range x with hr | hr | hr <;> simp [hr]
  have hweight (x : V) : l x =
      (if l x = 1 then 1 else 0) + (if l x = 2 then 2 else 0) +
        (if l x = 3 then 3 else 0) := by
    rcases range x with hr | hr | hr <;> simp [hr]
  have hcs := Finset.sum_congr (rfl : (Finset.univ : Finset V) = Finset.univ)
    (fun x _ => hcard x)
  have hws := Finset.sum_congr (rfl : (Finset.univ : Finset V) = Finset.univ)
    (fun x _ => hweight x)
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
    Finset.card_univ, Nat.nsmul_eq_mul, Nat.mul_one, h27] at hcs
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
    Nat.nsmul_eq_mul, Nat.mul_one, h56] at hws
  change 27 = layerCard l 1 + layerCard l 2 + layerCard l 3 at hcs
  change 56 = layerCard l 1 + layerCard l 2 * 2 + layerCard l 3 * 3 at hws

  have hOne := layer_edges_total R l 1 7 sym (fun x hx => by have hd := degree x; omega)
  have hThree := layer_edges_total R l 3 5 sym (fun x hx => by have hd := degree x; omega)
  change (∑ x : V, layerEdges R l 1 x) = layerCard l 1 * 7 at hOne
  change (∑ x : V, layerEdges R l 3 x) = layerCard l 3 * 5 at hThree
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun x _ => lower x)
  simp only [Finset.sum_add_distrib, hOne, h56, hThree, Finset.sum_const,
    Finset.card_univ, Nat.nsmul_eq_mul, h27] at hh
  omega
end R39RootBudget
#print axioms R39RootBudget.actual_root_singletons_le_four
