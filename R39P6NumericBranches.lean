module
public import R39P6ActualLedger
@[expose] public section


namespace R39SelectedRoot
open R39P56Root R39P56Tags R39P56Singleton R39P56RootEntry
open R39RootBudget R39RootActual R39CrossActual R39LayerThree
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_p6_numeric_branches (u v : V) (P : ActualP6Capacity R u v)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (hcap : ∀ x y, x≠y → ¬R x y → (Finset.univ.filter (fun z => R x z ∧ R y z)).card≤3)
    (h36 : Fintype.card V=36) (huv : R u v)
    (hr : ∀ q : RootBlack R u, actualLabel R u q=1 ∨ actualLabel R u q=2 ∨ actualLabel R u q=3)
    (low : layerCard (actualLabel R u) 1≤3)
    (h37 : 37≤edgeCount R (resid R u P.z)) :
    let z : RootBlack R u := ⟨P.z,P.roots.1.symm,fun h => P.roots.2.1 ((sym _ _).mp h)⟩
    let q := (qSet R u P.z v).card
    let m := edgeCount R (resid R u P.z)
    let D := ((resid R u P.z).filter (fun x => (tag R (left R u v) x).card=2)).card
    let d1 := layerEdges (inside R u) (actualLabel R u) 1 z
    let d3 := layerEdges (inside R u) (actualLabel R u) 3 z
    (q=1 ∧ 11≤D ∧ (D≤11 → m=37 ∧ D=11 ∧ d3+1=d1 ∧ d1=1 ∧
      layerCard (actualLabel R u) 1=3 ∧ eps (inside R u) (actualLabel R u) z=0)) ∨
    (q=2 ∧ 38≤m ∧ 10≤D ∧ d1=0 ∧ layerCard (actualLabel R u) 1=3 ∧
      (D≤10 → m=38 ∧ D=10 ∧ d3=0 ∧ eps (inside R u) (actualLabel R u) z=1)) := by
  have H := actual_p6_ledger R u v P sym irr tri h9 h8 hcap h36 huv hr
  dsimp only at H ⊢
  obtain ⟨hLayer,hDouble,hMargin,hEps⟩ := H
  rcases actual_p6_q_one_or_two R u v P sym irr tri h9 h8 hcap h36 huv h37 low with q|q
  · refine Or.inl ⟨q,by omega,fun h => ?_⟩
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
  · refine Or.inr ⟨q,by omega,by omega,by omega,by omega,fun h => ?_⟩
    exact ⟨by omega,by omega,by omega,by omega⟩

#print axioms actual_p6_numeric_branches
end R39SelectedRoot
