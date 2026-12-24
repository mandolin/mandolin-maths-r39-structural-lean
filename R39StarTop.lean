module
public import R39StarPairReal
public import R39StarP4Actual2
@[expose] public section


namespace R39StarTop
open R39LowClassification R39EightTwoExtras R39MuNames R39MuStraight
open R39RootActual R39CrossActual R39Skeleton R39Appendix R39StarSlot

variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

def side (u v : V) := (Finset.univ.filter (R u)).erase v

def Isolate (u v : V) : Prop :=
  (∃ x∈side R u v, ∀ y∈side R v u, ¬R x y) ∨
  (∃ y∈side R v u, ∀ x∈side R u v, ¬R x y)

theorem actual_star_selects (r : V) (zeta : RootBlack R r)
    (h36 : Fintype.card V=36)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : HasRedPair R 9)
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (hcap : ∀ x y, x≠y → ¬R x y → (Finset.univ.filter (fun z => R x z ∧ R y z)).card≤3)
    (hr : ∀ q : RootBlack R r, actualLabel R r q=1 ∨ actualLabel R r q=2 ∨ actualLabel R r q=3)
    (h3 : actualLabel R r zeta=3)
    (center : ∀ q : RootBlack R r, actualLabel R r q=3 → q≠zeta → R zeta.val q.val) :
    ∃ p : RootRed R r, actualSkeleton R r p=8 ∧ Isolate R r p.val := by
  classical
  have reg (x : V) : (Finset.univ.filter (fun y : V => R y x)).card=8 := by
    simpa only [sym x] using h8 x
  let T := (rootRed R r).filter (fun p => R p zeta.val)
  have hc : Fintype.card (Fin 3) ≤ Fintype.card {p : V // p∈T} := by
    rw [Fintype.card_fin,Fintype.card_subtype]
    have eqT : ({x | x∈T} : Finset V)=T := by ext x; simp
    rw [eqT]
    change 3≤actualLabel R r zeta
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  let P : Fin 3 ↪ V := f.trans ⟨Subtype.val,Subtype.val_injective⟩
  have Pmem (i : Fin 3) : P i∈T := (f i).property
  have Pz (i : Fin 3) : R (P i) zeta.val := (Finset.mem_filter.mp (Pmem i)).2
  have Pr (i : Fin 3) : R r (P i) := (Finset.mem_filter.mp (Finset.mem_filter.mp (Pmem i)).1).2
  let rootP (i : Fin 3) : RootRed R r := ⟨P i,Pr i⟩
  have s8 (i : Fin 3) : actualSkeleton R r (rootP i)=8 :=
    (actual_star_center_private_eight R r zeta sym tri reg hr h3 center
      (fun p => R39MuConnection.actualSkeleton_mu_ge_eight R r p h36 sym irr tri h9 h8 hcap)
      (rootP i) (Pz i)).2.1
  by_contra noIso
  have noI (i : Fin 3) : ¬Isolate R r (P i) := fun h => noIso ⟨rootP i,s8 i,h⟩
  let A (i : Fin 3) := side R r (P i)
  let B (i : Fin 3) := side R (P i) r
  have zB (i : Fin 3) : zeta.val∈B i :=
    Finset.mem_erase.mpr ⟨zeta.property.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Pz i⟩⟩
  have pA (i j : Fin 3) (hne : i≠j) : P j∈A i :=
    Finset.mem_erase.mpr ⟨fun H => hne (P.injective H).symm,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,Pr j⟩⟩
  have choosePair (i : Fin 3) :
      ∃ d : Fin 3, ∃ x : V, d≠i ∧ x∈B i ∧ x≠zeta.val ∧ R (P d) x ∧
        ∀ j y, j≠i → j≠d → y∈B i → R (P j) y → y=zeta.val := by
    have hm := s8 i
    rw [R39MuConnection.actualSkeleton_eq_cross R r (rootP i) tri] at hm
    obtain ⟨E,hA,hB,a,b,k,_,ha,hb,hd,hk,edge⟩ :=
      R39EightMaster.actual_eight_edge_only_three R r (P i) h36 (Pr i) sym irr tri h9 h8 hcap hm
    have ed (l t : Slot) : R (E (l,false)) (E (t,true)) ↔ (l,t)∈M a b := by
      simpa [Adj] using edge (l,false) (t,true)
    have hL : ∃ y, (none,y)∈M a b := by
      by_contra noL
      apply noI i
      refine Or.inl ⟨E (none,false),(hA _).mpr ⟨none,rfl⟩,?_⟩
      intro y hy H
      obtain ⟨t,rfl⟩ := (hB y).mp hy
      exact noL ⟨t,(ed none t).mp H⟩
    have hR : ∃ x, (x,none)∈M a b := by
      by_contra noR
      apply noI i
      refine Or.inr ⟨E (none,true),(hB _).mpr ⟨none,rfl⟩,?_⟩
      intro x hx H
      obtain ⟨t,rfl⟩ := (hA x).mp hx
      exact noR ⟨t,(ed t none).mp H⟩
    have hpp : k=.p4 := p4_from_no_isolates a b k ha hb hd hk hL hR
    subst k
    have others : ∀ i : Fin 3, ∃ j k : Fin 3, i≠j ∧ i≠k ∧ j≠k := by decide
    obtain ⟨j,k,hij,hik,hjk⟩ := others i
    obtain ⟨d,x,hdx,hxB,hxz,hdred,hu⟩ :=
      real_p4_partner R E a b (A i) (B i) hA hB ed ha hb hd hL hR
        (P j) (P k) zeta.val (pA i j hij) (pA i k hik) (zB i)
        (fun H => hjk (P.injective H)) (Pz j) (Pz k)
    rcases hdx with rfl|rfl
    · exact ⟨j,x,hij.symm,hxB,hxz,hdred,fun l y hl hlj hy HH =>
        hu (P l) y (pA i l hl.symm) hy (fun H => hlj (P.injective H)) (Pz l) HH⟩
    · exact ⟨k,x,hik.symm,hxB,hxz,hdred,fun l y hl hlk hy HH =>
        hu (P l) y (pA i l hl.symm) hy (fun H => hlk (P.injective H)) (Pz l) HH⟩
  choose d x hh using choosePair
  let row (i : Fin 3) (p : V) := (B i).filter (R p)
  have hcols (i : Fin 3) (y : V) : y∈B i ↔ R y (P i) ∧ y≠r := by
    simp [B,side,sym (P i) y,and_comm]
  have hrow (i j : Fin 3) (y : V) : y∈row i (P j) ↔ y∈B i ∧ R y (P j) := by
    simp [row,sym (P j) y]
  apply R39StarP4Actual.actual_star_private_p4_no R P r zeta.val B row d x hcols hrow
  · intro i j _
    exact (hrow i j _).mpr ⟨zB i,(sym _ _).mp (Pz j)⟩
  · exact fun i => (hh i).1
  · intro i
    exact ⟨(hh i).2.2.1,(hrow i (d i) _).mpr ⟨(hh i).2.1,(sym _ _).mp (hh i).2.2.2.1⟩⟩
  · intro i j hne hnd
    ext y
    constructor
    · intro H
      obtain ⟨hy,hyj⟩ := (hrow i j y).mp H
      exact Finset.mem_singleton.mpr ((hh i).2.2.2.2 j y hne.symm hnd hy ((sym _ _).mp hyj))
    · intro H
      rw [Finset.mem_singleton.mp H]
      exact (hrow i j _).mpr ⟨zB i,(sym _ _).mp (Pz j)⟩

#print axioms actual_star_selects
end R39StarTop
