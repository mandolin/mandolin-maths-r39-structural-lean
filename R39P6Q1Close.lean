module
public import R39P6Q1OneAux
public import R39Q1RowOmitTriple
@[expose] public section


namespace R39DoubleLedger
open R39P56Tags R39P56Support R39P56Root R39P56Singleton R39SelectedRoot
open R39StarTop R39RootActual R39CrossActual R39RootBudget R39Skeleton R39LowClassification
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_p6_q1_impossible (u v : V) (C : ActualP6Capacity R u v)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (hcap : ∀ a b, a≠b → ¬R a b → (Finset.univ.filter (fun x => R a x ∧ R b x)).card≤3)
    (h36 : Fintype.card V=36) (huv : R u v)
    (h37 : 37≤R39P56RootEntry.edgeCount R (resid R u C.z))
    (hr : ∀ q : RootBlack R u, actualLabel R u q=1 ∨ actualLabel R u q=2 ∨ actualLabel R u q=3)
    (rows : ∀ x, layerEdges (inside R u) (actualLabel R u) 1 x+actualLabel R u x ≤
      layerEdges (inside R u) (actualLabel R u) 3 x+2)
    (low : layerCard (actualLabel R u) 1≤3)
    (hq : (qSet R u C.z v).card=1) : False := by
  classical
  let P := left R u v
  let Z := resid R u C.z
  let T := block R u C.z v
  let L := targets R P Z
  let b := C.E (none,false)
  let d := C.E (some C.k,true)
  let z : RootBlack R u := ⟨C.z,C.roots.1.symm,fun h => C.roots.2.1 ((sym _ _).mp h)⟩
  obtain ⟨r,hqr⟩ := Finset.card_eq_one.mp hq
  obtain ⟨hm,hw1,fullB,_,a,p,hap,hM,tr,_⟩ :=
    actual_p6_q1_one_aux R u v C sym irr tri h9 h8 hcap h36 huv h37 r hqr
  have hBT : b∈P := (C.left _).mpr ⟨none,rfl⟩
  have hbL : b∉L := by
    have H : b∈P \ L := by rw [hM]; simp [b]
    exact (Finset.mem_sdiff.mp H).2
  have TL (x : RootBlack R u) : label R u x.val=actualLabel R u x := by
    apply congrArg Finset.card
    ext y
    simp only [rootRed,Finset.mem_filter,Finset.mem_univ,true_and,sym x.val y]
  have hz1 : actualLabel R u z=1 := by
    have E : (rootRed R u).filter (fun x => R x z.val)={v} := by
      ext x
      simp only [rootRed,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact ⟨fun h => C.roots.2.2.2 x h.1 ((sym _ _).mp h.2),
         by rintro rfl; exact ⟨huv,(sym _ _).mp C.roots.2.2.1⟩⟩
    unfold actualLabel
    rw [E,Finset.card_singleton]
  have M := actual_p6_ledger R u v C sym irr tri h9 h8 hcap h36 huv hr
  dsimp only at M
  have d1z : layerEdges (inside R u) (actualLabel R u) 1 z=1 := by
    have H := M.1
    rw [hq] at H
    change layerCard (actualLabel R u) 1=1+layerEdges (inside R u) (actualLabel R u) 1 z+1 at H
    have H' := M.2.2.1
    change R39P56RootEntry.edgeCount R Z=37 at hm
    change R39P56RootEntry.edgeCount R Z + layerEdges (inside R u) (actualLabel R u) 1 z =
      38 + layerEdges (inside R u) (actualLabel R u) 3 z at H'
    omega
  have d3z : layerEdges (inside R u) (actualLabel R u) 3 z=0 := by
    have H' := M.2.2.1
    change R39P56RootEntry.edgeCount R Z=37 at hm
    change R39P56RootEntry.edgeCount R Z + layerEdges (inside R u) (actualLabel R u) 1 z =
      38 + layerEdges (inside R u) (actualLabel R u) 3 z at H'
    rw [d1z,hm] at H'
    omega
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0<(missingDoubles R P Z).card by rw [hw1]; decide)
  have tw := missing_tag_fixed_of_pair R a b (by
    intro hh
    rcases hap with ⟨hh',_⟩|⟨hh',_⟩
    · have E : (some C.j : R39LowClassification.Slot)=none := congrArg Prod.fst (C.E.injective (hh'.symm.trans hh)); cases E
    · have E : (some C.k : R39LowClassification.Slot)=none := congrArg Prod.fst (C.E.injective (hh'.symm.trans hh)); cases E) hM w hw
  have row := actual_left_residual_row_le_six R u C.z v b sym irr tri h9 h8 huv C.roots.2.2.1 C.roots.2.1
    C.roots.2.2.2 hBT
  have LC : L.card=5 := by
    have H := (actual_p6_capacity_parts R u v C sym irr tri h8 huv hcap).2.1
    change L.card=4+(qSet R u C.z v).card at H
    omega
  have triple (x : V) (hxZ : x∈Z) (hx3 : (tag R P x).card=3) :
      a∈tag R P x ∨ p∈tag R P x := by
    have hbN := full_five_support_omits_triple R b w row sym LC hbL fullB hw
      (by rw [tw]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) x hxZ hx3
    by_contra! hn
    apply actual_triple_not_all_T_single_targets R C.setup T (Finset.filter_subset _ _)
      (actual_single_root_T_exact R u C.z v C.roots.1 sym tri h8 huv C.roots.2.2.1).2 x hxZ hx3
    intro c hc
    have hcP := (Finset.mem_filter.mp hc).1
    have hcL : c∈L := by
      by_contra HH
      have W : c∈P \ L := Finset.mem_sdiff.mpr ⟨hcP,HH⟩
      rw [hM] at W
      rcases Finset.mem_insert.mp W with hh|hh
      · exact hn.1 (hh ▸ hc)
      · have hcB : c=b := Finset.mem_singleton.mp hh
        exact hbN (hcB ▸ hc)
    obtain ⟨_,y,hyZ,ty⟩ := Finset.mem_filter.mp hcL
    by_cases hh : R v y
    · exact ⟨y,Finset.mem_filter.mpr ⟨hyZ,hh⟩,ty⟩
    · have Hq : y∈qSet R u C.z v := Finset.mem_filter.mpr ⟨hyZ,hh,by change (tag R P y).card=1; rw [ty,Finset.card_singleton]⟩
      rw [hqr] at Hq
      rw [Finset.mem_singleton.mp Hq] at ty
      exact (hn.2 ((Finset.singleton_inj.mp (ty.symm.trans tr)) ▸ hc)).elim
  have hdT : d∈T := (C.T _).mpr ⟨C.k,rfl⟩
  have hdZ : d∈Z := (Finset.mem_filter.mp hdT).1
  have hdVr : R v d := (Finset.mem_filter.mp hdT).2
  let dd : RootBlack R u := ⟨d,(Finset.mem_filter.mp hdZ).2.1,
    fun h => (Finset.mem_filter.mp hdZ).2.2.2.1 ((sym _ _).mp h)⟩
  have td : tag R P d={a,p} := by
    rcases hap with ⟨hA,hP⟩|⟨hA,hP⟩
    · rw [hA,hP]; exact C.double2
    · rw [hA,hP]; exact C.double2.trans (Finset.pair_comm _ _)
  have hD3 : actualLabel R u dd=3 := by
    rw [←TL dd]
    change label R u d=3
    rw [label_split R u v d huv,if_pos ((sym _ _).mp hdVr)]
    have hh : C.E (some C.j,false)≠C.E (some C.k,false) := fun H => C.ids.2.2
      (Option.some.inj (congrArg Prod.fst (C.E.injective H)))
    have ht : tag R P d={C.E (some C.j,false),C.E (some C.k,false)} := C.double2
    change (tag R P d).card+1=3
    rw [ht,Finset.card_pair hh]
  have noEdges : layerEdges (inside R u) (actualLabel R u) 3 dd=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨_,hyr,hy3⟩ := Finset.mem_filter.mp hy
    have Hyz : y.val≠C.z := by
      intro H
      have E : y=z := Subtype.ext H
      rw [E,hz1] at hy3
      omega
    have hZy : ¬R C.z y.val := by
      intro H
      have hyC : y∈Finset.univ.filter (fun w : RootBlack R u => inside R u w z ∧ actualLabel R u w=3) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,(sym _ _).mp H,hy3⟩
      have F := Finset.card_pos.mpr ⟨y,hyC⟩
      change 0<layerEdges (inside R u) (actualLabel R u) 3 z at F
      omega
    have hyZ : y.val∈Z := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,y.property.1,Hyz,(fun H => y.property.2 ((sym _ _).mp H)),hZy⟩
    by_cases thy : y.val∈T
    · exact (actual_single_root_T_exact R u C.z v C.roots.1 sym tri h8 huv C.roots.2.2.1).2
        _ thy _ hdT hyr
    · have noV : ¬R y.val v := fun H => thy (Finset.mem_filter.mpr ⟨hyZ,(sym _ _).mp H⟩)
      rw [←TL y,label_split R u v y.val huv,if_neg noV,Nat.add_zero] at hy3
      rcases triple y.val hyZ hy3 with ha|hp
      · exact shared_tag_black R P y.val d a sym tri ha (by simp [td]) hyr
      · exact shared_tag_black R P y.val d p sym tri hp (by simp [td]) hyr
  have K := rows dd
  rw [hD3,noEdges] at K
  omega

#print axioms actual_p6_q1_impossible
end R39DoubleLedger

