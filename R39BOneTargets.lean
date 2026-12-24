module
public import R39P56Singleton
public import R39Appendix
@[expose] public section


namespace R39BOneTargets
open R39Skeleton R39CrossActual R39RootActual R39RootBudget
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

abbrev sourceLayer (r : V) := {q : RootBlack R r // actualLabel R r q=1}
abbrev targets (r : V) := {p : RootRed R r // singleCount R r p=1}

theorem all_distinct_actual_single_targets (r : V)
    (sym : ∀ a b, R a b ↔ R b a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (reg : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card=8)
    (h9 : HasRedPair R 9) (h3 : layerCard (actualLabel R r) 1=3) :
    ∃ f : Fin 3 ↪ RootRed R r, ∀ i, singleCount R r (f i)=1 := by
  classical
  have hc : Fintype.card (Fin 3) ≤ Fintype.card (sourceLayer R r) := by
    unfold sourceLayer
    rw [Fintype.card_fin,Fintype.card_subtype]
    change 3≤layerCard (actualLabel R r) 1
    omega
  obtain ⟨q⟩ := Function.Embedding.nonempty_of_card_le hc
  have chooseP (i : Fin 3) : ∃ p : RootRed R r, (q i).val∈privateColumns R r p ∧
      singleCount R r p=1 := actual_single_target R r sym tri reg h9 (q i).val (q i).property
  choose f hf hs using chooseP
  have hinj : Function.Injective f := by
    intro i j hij
    apply q.injective
    apply Subtype.ext
    have hji : (q j).val∈privateColumns R r (f i) := hij.symm ▸ hf j
    exact neighboring_single_tags_unique R r (f i) sym tri reg h9
      (hf i) hji (q i).property (q j).property
  exact ⟨⟨f,hinj⟩,hs⟩

#print axioms all_distinct_actual_single_targets
end R39BOneTargets
