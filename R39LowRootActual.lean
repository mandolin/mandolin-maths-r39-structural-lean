module
public import R39BOneActual
public import R39BOneTargets
@[expose] public section


namespace R39LowRootActual
open R39Skeleton R39CrossActual R39RootActual R39RootBudget R39Appendix
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

def IncidentEightWithIsolate (r : V) : Prop :=
  ∃ p : RootRed R r, actualSkeleton R r p=8 ∧
    ∃ q∈privateColumns R r p, actualLabel R r q=1

variable (r : V)
    (h36 : Fintype.card V=36)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : HasRedPair R 9)
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (hcap : ∀ x y, x≠y → ¬R x y → (Finset.univ.filter (fun z => R x z ∧ R y z)).card≤3)
    (hr : ∀ q : RootBlack R r, actualLabel R r q=1 ∨ actualLabel R r q=2 ∨ actualLabel R r q=3)
    (allhr : ∀ a (z : RootBlack R a), actualLabel R a z≤3)

include h36 sym irr tri h9 h8 hcap hr allhr

theorem actual_two (htwo : layerCard (actualLabel R r) 1=2)
    (rows : ∀ x, layerEdges (inside R r) (actualLabel R r) 1 x+actualLabel R r x ≤
      layerEdges (inside R r) (actualLabel R r) 3 x+2) :
    IncidentEightWithIsolate R r := by
  have reg (x : V) : (Finset.univ.filter (fun y : V => R y x)).card=8 := by
    simpa only [sym x] using h8 x
  have H := actual_layer_three_eq_singles_add_two R r sym irr tri reg h36 hr
  have hfour : layerCard (actualLabel R r) 3=4 := by omega
  exact actual_b1_two_selects_same_root R r sym tri reg h9 hr allhr
    (fun p => R39MuConnection.actualSkeleton_mu_ge_eight R r p h36 sym irr tri h9 h8 hcap)
    htwo hfour rows

theorem actual_three_nonstar (h3 : layerCard (actualLabel R r) 1=3)
    (s : Shape5) (e : Fin 5 ↪ RootBlack R r)
    (he : ∀ q : RootBlack R r, actualLabel R r q=3 → ∃ i, e i=q)
    (hred : ∀ i j, shapeRel s i j → inside R r (e i) (e j)) :
    IncidentEightWithIsolate R r := by
  have reg (x : V) : (Finset.univ.filter (fun y : V => R y x)).card=8 := by
    simpa only [sym x] using h8 x
  obtain ⟨p,hsl⟩ := R39BOneTargets.all_distinct_actual_single_targets R r sym tri reg h9 h3
  obtain ⟨i,hi⟩ := actual_nonstar_low_root_select R r sym tri reg hr allhr
    (fun p => R39MuConnection.actualSkeleton_mu_ge_eight R r p h36 sym irr tri h9 h8 hcap)
    p hsl s e he hred
  have hs := hsl i
  unfold singleCount at hs
  have hp : 0 < ((privateColumns R r (p i)).filter (fun q => actualLabel R r q=1)).card := by omega
  obtain ⟨q,hq⟩ := Finset.card_pos.mp hp
  exact ⟨p i,hi,q,(Finset.mem_filter.mp hq).1,(Finset.mem_filter.mp hq).2⟩

#print axioms actual_two
#print axioms actual_three_nonstar
end R39LowRootActual
