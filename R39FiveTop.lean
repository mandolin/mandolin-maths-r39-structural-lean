module
public import R39FiveCard
public import R39FiveExtract
@[expose] public section


namespace R39FiveShapes
open R39Appendix R39RootBudget R39LayerThree R39RootActual R39Skeleton R39CrossActual

set_option maxHeartbeats 420000 in
theorem actual_three_selects {V : Type} [Fintype V] [LinearOrder V]
    (R : V → V → Prop) [DecidableRel R] (r : V)
    (h36 : Fintype.card V=36)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : HasRedPair R 9)
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (hcap : ∀ x y, x≠y → ¬R x y → (Finset.univ.filter (fun z => R x z ∧ R y z)).card≤3)
    (hr : ∀ q : RootBlack R r, actualLabel R r q=1 ∨ actualLabel R r q=2 ∨ actualLabel R r q=3)
    (allhr : ∀ a (z : RootBlack R a), actualLabel R a z≤3)
    (h1 : layerCard (actualLabel R r) 1=3)
    (rows : ∀ x, layerEdges (inside R r) (actualLabel R r) 1 x+actualLabel R r x ≤
      layerEdges (inside R r) (actualLabel R r) 3 x+2) :
    ∃ p : RootRed R r, actualSkeleton R r p=8 ∧ R39StarTop.Isolate R r p.val := by
  classical
  have reg (x : V) : (Finset.univ.filter (fun y : V => R y x)).card=8 := by
    simpa only [sym x] using h8 x
  let l := actualLabel R r
  let E := inside R r
  letI : DecidableRel E := fun a b => inferInstanceAs (Decidable (inside R r a b))
  have ss (x y : RootBlack R r) : E x y ↔ E y x := sym _ _
  have ii (x : RootBlack R r) : ¬E x x := irr _
  have tt (x y z : RootBlack R r) : E x y → E y z → ¬E z x := tri _ _ _
  have h3 : layerCard l 3=5 := by
    have H := actual_layer_three_eq_singles_add_two R r sym irr tri reg h36 hr
    change layerCard l 3=layerCard l 1+2 at H
    change layerCard l 1=3 at h1
    omega
  dbg_trace "passed h3"
  let S := layer l 3
  have hs : S.card=5 := h3
  have opt := actual_layer_three_edge_options E l ss ii tt
    (actual_root_black_card R r h36 (irr r) (reg r))
    (actual_root_label_total R r sym irr tri reg)
    (actual_degree_add_label R r sym reg) h1 h3 rows
  dbg_trace "passed opt"
  let o := S.orderIsoOfFin hs
  let G : Fin 5 → Fin 5 → Prop := fun u v => E (o u).val (o v).val
  letI : DecidableRel G := fun a b => inferInstanceAs (Decidable (E (o a).val (o b).val))
  let f := fun k : Fin 10 => decide (G (edgeTag k).1 (edgeTag k).2)
  let m := encode f
  have hAdj (a b : Fin 5) : adj m.val a b=true ↔ G a b :=
    adj_encode (R := G) (fun a b => ss _ _) (fun a => ii _) a b
  dbg_trace "passed hAdj"
  have len : (bitEdges m.val).length=3 ∨ (bitEdges m.val).length=4 := by
    rw [actual_encoded_card E S hs]
    exact opt
  dbg_trace "passed len"
  have iso (i : Fin 5) : ∃ j : Fin 5, G i j := by
    let x := (o i).val
    have hx : l x=3 := (Finset.mem_filter.mp (o i).property).2
    have H := rows x
    change layerEdges E l 1 x + l x ≤ layerEdges E l 3 x + 2 at H
    have hp : 0<layerEdges E l 3 x := by omega
    obtain ⟨y,hy⟩ := Finset.card_pos.mp hp
    have hy' := (Finset.mem_filter.mp hy).2
    let j := o.symm ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy'.2⟩⟩
    refine ⟨j,?_⟩
    have hj : (o j).val=y := congrArg Subtype.val (o.apply_symm_apply _)
    change E x (o j).val
    rw [hj]
    exact (ss _ _).mp hy'.1
  dbg_trace "passed iso"
  have validM : valid m.val=true := by
    unfold valid
    simp only [Bool.and_eq_true]
    constructor
    · constructor
      · rcases len with h|h <;> simp [h]
      · apply List.all_eq_true.mpr
        intro i _
        obtain ⟨j,hj⟩ := iso i
        exact List.any_eq_true.mpr ⟨j,List.mem_finRange _,(hAdj i j).mpr hj⟩
    · apply List.all_eq_true.mpr
      intro i _
      apply List.all_eq_true.mpr
      intro j _
      apply List.all_eq_true.mpr
      intro k _
      cases a : adj m.val i j <;> cases b : adj m.val j k <;> cases c : adj m.val k i
      all_goals first | exact (tt _ _ _ ((hAdj i j).mp a) ((hAdj j k).mp b) ((hAdj k i).mp c)).elim | simp [a,b,c]
  dbg_trace "passed valid"
  rcases five_chart_from_cert G (fun a b => ss _ _) (fun a => ii _) validM with ⟨e,s,hedge⟩|⟨z,hz⟩
  · let em : Fin 5 ↪ RootBlack R r :=
      e.trans (o.toEquiv.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩)
    have he (q : RootBlack R r) (hq : l q=3) : ∃ i, em i=q := by
      let a := o.symm ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩⟩
      obtain ⟨i,hi⟩ := Finite.surjective_of_injective e.injective a
      exact ⟨i,by change (o (e i)).val=q; rw [hi]; exact congrArg Subtype.val (o.apply_symm_apply _)⟩
    obtain ⟨p,hp,q,hq,hq1⟩ := R39LowRootActual.actual_three_nonstar R r h36 sym irr tri h9 h8 hcap hr allhr h1 s em he hedge
    refine ⟨p,hp,Or.inr ⟨q.val,?_ ,?_⟩⟩
    · exact Finset.mem_erase.mpr ⟨q.property.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hq).2⟩⟩
    · intro x hx hE
      have H := actual_skeleton_col_degree R r p q hq
      rw [hq1] at H
      have hx' := Finset.mem_erase.mp hx
      have hum : x∈(redTargets R r q).erase p.val := by
        refine Finset.mem_erase.mpr ⟨hx'.1,Finset.mem_filter.mpr ⟨?_,hE⟩⟩
        simpa [rootRed] using (Finset.mem_filter.mp hx'.2).2
      have C := Finset.card_pos.mpr ⟨x,hum⟩
      omega
  · refine R39StarTop.actual_star_selects R r (o z).val h36 sym irr tri h9 h8 hcap hr
      (Finset.mem_filter.mp (o z).property).2 ?_
    intro q hq hn
    let j := o.symm ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩⟩
    have hj : (o j).val=q := congrArg Subtype.val (o.apply_symm_apply _)
    have hnj : j≠z := fun h => hn (hj.symm.trans (congrArg (fun t : Fin 5 => (o t).val) h))
    have h := hz j hnj
    change E (o z).val (o j).val at h
    rwa [hj] at h

#print axioms actual_three_selects
end R39FiveShapes

