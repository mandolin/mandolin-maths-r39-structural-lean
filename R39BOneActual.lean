module
public import R39BOneOverlap
public import R39MuConnection
@[expose] public section


namespace R39BOneActual
open R39RootActual R39RootBudget R39CrossActual R39Skeleton R39MuNames
open R39LowClassification R39EightTwoExtras R39BOneOverlap
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem embedded_col_eq (r : V) (p : RootRed R r)
    (E : Vert ↪ V) (M : Finset (Slot×Slot))
    (hE : ∀ v, v∈(Finset.univ.filter (R r)).erase p.val ↔ ∃ i, E (i,false)=v)
    (edge : ∀ x y, R (E x) (E y) ↔ Adj M x y)
    (q : RootBlack R r) (j : Slot) (heq : E (j,true)=q.val) :
    (col M j).map (⟨fun i => E (i,false),fun i j h => congrArg Prod.fst (E.injective h)⟩ : Slot ↪ V)
      = (redTargets R r q).erase p.val := by
  classical
  ext x
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
    have hh := (Finset.mem_filter.mp hi).2
    have hL := (hE (E (i,false))).mpr ⟨i,rfl⟩
    have ⟨hne,hR⟩ := Finset.mem_erase.mp hL
    have hred : R (E (i,false)) q.val := by
      rw [←heq,edge]
      simpa [Adj] using hh
    exact Finset.mem_erase.mpr ⟨hne,Finset.mem_filter.mpr ⟨hR,hred⟩⟩
  · intro h
    obtain ⟨hn,hm⟩ := Finset.mem_erase.mp h
    obtain ⟨hR,hr⟩ := Finset.mem_filter.mp hm
    obtain ⟨i,rfl⟩ := (hE x).mp (Finset.mem_erase.mpr ⟨hn,hR⟩)
    refine Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    rw [←heq,edge] at hr
    simpa [Adj] using hr

theorem actual_eight_double_columns_overlap (r : V) (p : RootRed R r)
    (h36 : Fintype.card V=36)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : HasRedPair R 9)
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (hcap : ∀ x y, x≠y → ¬R x y → (Finset.univ.filter (fun z => R x z ∧ R y z)).card≤3)
    (hmu : actualSkeleton R r p=8)
    (q q' : RootBlack R r) (hne : q≠q') (hq : q∈privateColumns R r p)
    (hq' : q'∈privateColumns R r p)
    (h3 : actualLabel R r q=3) (h3' : actualLabel R r q'=3) :
    ∃ t, t∈(redTargets R r q).erase p.val ∧ t∈(redTargets R r q').erase p.val := by
  have hm := hmu
  rw [R39MuConnection.actualSkeleton_eq_cross R r p tri] at hm
  obtain ⟨E,hE,hE',a,b,k,_,_,_,hdesc,hkind,edge⟩ :=
    R39EightMaster.actual_eight_edge_only_three R r p.val h36 p.property sym irr tri h9 h8 hcap hm
  have hR (q : RootBlack R r) (hq : q∈privateColumns R r p) :
      ∃ j, E (j,true)=q.val := by
    have hpq := (Finset.mem_filter.mp hq).2
    exact (hE' q.val).mp
      (Finset.mem_erase.mpr ⟨q.property.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpq⟩⟩)
  obtain ⟨i,hi⟩ := hR q hq
  obtain ⟨j,hj⟩ := hR q' hq'
  have hn : i≠j := by
    intro h
    subst j
    exact hne (Subtype.ext (hi.symm.trans hj))
  let M := matchingSix∪{a,b}
  have hcol := embedded_col_eq R r p E M hE edge q i hi
  have hcol' := embedded_col_eq R r p E M hE edge q' j hj
  have h2 := congrArg Finset.card hcol
  have h2' := congrArg Finset.card hcol'
  rw [Finset.card_map] at h2 h2'
  change (col M i).card=_ at h2
  change (col M j).card=_ at h2'
  have hh := actual_skeleton_col_degree R r p q hq
  have hh' := actual_skeleton_col_degree R r p q' hq'
  rw [h3] at hh
  rw [h3'] at hh'
  have hx2 : (col M i).card=2 := by omega
  have hy2 : (col M j).card=2 := by omega
  obtain ⟨t,ht,ht'⟩ := actual_good_right_slots_share a b k hdesc hkind i j hn hx2 hy2
  exact ⟨E (t,false),hcol ▸ Finset.mem_map.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩,rfl⟩,
    hcol' ▸ Finset.mem_map.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht'⟩,rfl⟩⟩

theorem actual_b1_in_two_three_four (r : V)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (h36 : Fintype.card V=36) (h9 : HasRedPair R 9)
    (hcap : ∀ x y, x≠y → ¬R x y → (Finset.univ.filter (fun z => R x z ∧ R y z)).card≤3)
    (hr : ∀ q : RootBlack R r, actualLabel R r q=1 ∨ actualLabel R r q=2 ∨ actualLabel R r q=3)
    (rows : ∀ x, layerEdges (inside R r) (actualLabel R r) 1 x+actualLabel R r x ≤
      layerEdges (inside R r) (actualLabel R r) 3 x+2) :
    layerCard (actualLabel R r) 1=2 ∨ layerCard (actualLabel R r) 1=3 ∨ layerCard (actualLabel R r) 1=4 := by
  have reg (x : V) : (Finset.univ.filter (fun y : V => R y x)).card=8 := by
    simpa only [sym x] using h8 x
  exact actual_b1_two_three_four R r sym irr tri reg h36 hr
    (fun p => R39MuConnection.actualSkeleton_mu_ge_eight R r p h36 sym irr tri h9 h8 hcap)
    (fun p hmu => actual_eight_double_columns_overlap R r p h36 sym irr tri h9 h8 hcap hmu)
    rows

#print axioms actual_eight_double_columns_overlap
#print axioms actual_b1_in_two_three_four
end R39BOneActual
