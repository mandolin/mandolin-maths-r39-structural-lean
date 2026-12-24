module
public import R39ActualFiveCount
public import R39ActualFourRows
public import R39Tau
@[expose] public section

namespace R39DoubleLedger
open R39RootBudget R39RootActual R39CrossActual R39Range
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

/-- The 36-vertex internal argument, with its local row inputs stated. -/
theorem actual_no_36_from_mother_rows
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a) (h9 : HasRedPair R 9)
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8) (h36 : Fintype.card V=36)
    (hcap : ∀ a b, a≠b → ¬R a b → (Finset.univ.filter (fun x => R a x ∧ R b x)).card≤3)
    (hr : ∀ u (x : RootBlack R u), actualLabel R u x=1 ∨ actualLabel R u x=2 ∨ actualLabel R u x=3)
    (rows : ∀ u x, layerEdges (inside R u) (actualLabel R u) 1 x+actualLabel R u x≤
      layerEdges (inside R u) (actualLabel R u) 3 x+2) : False := by
  have reg (x : V) : (Finset.univ.filter (fun y : V => R y x)).card=8 := by
    simpa only [sym x] using h8 x
  have h4 (u : V) := actual_four_from_mother_rows R u sym irr tri h9 h8 h36 hcap hr rows
  have hN := actual_all_five_23688 R h36
    (fun r => actual_rooted_five_658 R r sym irr tri reg h36 (hr r) (rows r) (h4 r))
  have H := actual_directed_five_walks_multiple_of_five R sym irr tri
  rw [hN] at H
  exact (by decide : ¬ (5 ∣ (23688:ℕ))) H

/-- Lower-order inputs are named hypotheses; this does not claim to prove
the published Ramsey numbers or the small extremal edge bounds anew. -/
theorem actual_no_36_from_published_bounds
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h36 : Fintype.card V=36) (h9 : HasRedPair R 9)
    (h28 : ∀ f : Fin 28 ↪ V, ∃ g : Fin 8 ↪ Fin 28, ∀ i j, ¬R (f (g i)) (f (g j)))
    (h23 : ∀ f : Fin 23 ↪ V, ∃ g : Fin 7 ↪ Fin 23, ∀ i j, ¬R (f (g i)) (f (g j)))
    (bound : ∀ r, R39Tau.PublishedBounds R r) : False := by
  have reg := actual_degree_eight R sym irr tri h36 h9 h28
  have h8 (x : V) : (Finset.univ.filter (R x)).card=8 := by simpa only [sym x] using reg x
  have hr (r : V) := R39Tau.actual_label_one_two_three R r sym irr tri reg h36 h9 h23 (bound r)
  have rows (r : V) := R39Tau.actual_rows_after_label_four_exclusion R r sym irr tri h36 h9 h28 h23 (bound r)
  have cap (a b : V) (ne : a≠b) (nb : ¬R a b) :
      (Finset.univ.filter (fun x => R a x ∧ R b x)).card≤3 := by
    let x : RootBlack R a := ⟨b,ne.symm,fun h => nb ((sym _ _).mp h)⟩
    have h : (Finset.univ.filter (fun y => R a y ∧ R b y)).card=actualLabel R a x := by
      apply congrArg Finset.card
      ext q
      simp [rootRed,sym b q,x]
    rw [h]
    rcases hr a x with H|H|H <;> omega
  exact actual_no_36_from_mother_rows R sym irr tri h9 h8 h36 cap hr rows

#print axioms actual_no_36_from_mother_rows
#print axioms actual_no_36_from_published_bounds
end R39DoubleLedger

