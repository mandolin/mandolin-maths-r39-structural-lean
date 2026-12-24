module
public import R39ActualNo36
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
@[expose] public section
open scoped BigOperators
namespace R39Platform
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]
abbrev RootBlack (r : V) := {z : V // z ≠ r ∧ ¬ R z r}
def PublishedBounds (r : V) : Prop :=
  ∀ k : ℕ, 1≤k → k≤4 →
    ∀ (S : Finset (RootBlack R r)), S.card=18+k →
    (∀ f : Fin 7 ↪ {y : RootBlack R r // y∈S},
      ∃ i j, i≠j ∧ R (f i).val.val (f j).val.val) →
    (∀ a b c : {y : RootBlack R r // y∈S},
      R a.val.val b.val.val → R b.val.val c.val.val → ¬ R c.val.val a.val.val) →
    (if k=1 then 37 else if k=2 then 44 else if k=3 then 51 else 59) ≤
      ∑ a ∈ S, ∑ b ∈ S, if a<b ∧ R a.val b.val then (1:ℕ) else 0
theorem no36
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h36 : Fintype.card V=36)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (h28 : ∀ f : Fin 28 ↪ V, ∃ g : Fin 8 ↪ Fin 28, ∀ i j, ¬R (f (g i)) (f (g j)))
    (h23 : ∀ f : Fin 23 ↪ V, ∃ g : Fin 7 ↪ Fin 23, ∀ i j, ¬R (f (g i)) (f (g j)))
    (bound : ∀ r, PublishedBounds R r) : False := by
  exact R39DoubleLedger.actual_no_36_from_published_bounds R sym irr tri h36 h9 h28 h23 bound
end R39Platform
#print axioms R39Platform.no36
