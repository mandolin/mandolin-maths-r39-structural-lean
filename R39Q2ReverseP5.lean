module
public import R39Q2ReverseMuEight
public import R39Q2OrientedMu
public import R39P6QZeroReal
@[expose] public section

namespace R39DoubleLedger
open R39P56Tags R39P56Support R39P56Root R39P56Singleton R39SelectedRoot
open R39LayerThree R39StarTop R39RootActual R39CrossActual R39RootBudget R39Skeleton
open R39MuNames R39EightTwoExtras R39LowClassification
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem q2Mu_symm (a b : V) (sym : ∀ x y, R x y ↔ R y x) :
    q2Mu R a b=q2Mu R b a := by
  let A := (Finset.univ.filter (R a)).erase b
  let B := (Finset.univ.filter (R b)).erase a
  let F := (A ×ˢ B).filter (fun k => R k.1 k.2)
  let G := (B ×ˢ A).filter (fun k => R k.1 k.2)
  have ex (x : V×V) (hx : x∈F) : x.swap∈G := by
    obtain ⟨h,red⟩ := Finset.mem_filter.mp hx
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb,ha⟩,(sym _ _).mp red⟩
  have ey (x : V×V) (hx : x∈G) : x.swap∈F := by
    obtain ⟨h,red⟩ := Finset.mem_filter.mp hx
    obtain ⟨hb,ha⟩ := Finset.mem_product.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,(sym _ _).mp red⟩
  let e : {x // x∈F} ≃ {x // x∈G} :=
    ⟨fun x => ⟨x.val.swap,ex x.val x.property⟩,fun x => ⟨x.val.swap,ey x.val x.property⟩,
      fun x => Subtype.ext (by change x.val.swap.swap=x.val; simp),fun x => Subtype.ext (by change x.val.swap.swap=x.val; simp)⟩
  have H := Fintype.card_congr e
  rwa [Fintype.card_coe,Fintype.card_coe] at H

theorem actual_p6_q2_forces_reverse_p5 (u v : V) (C : ActualP6Capacity R u v)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (hcap : ∀ a b, a≠b → ¬R a b → (Finset.univ.filter (fun x => R a x ∧ R b x)).card≤3)
    (h36 : Fintype.card V=36) (huv : R u v)
    (hr : ∀ q : RootBlack R u, actualLabel R u q=1 ∨ actualLabel R u q=2 ∨ actualLabel R u q=3)
    (rows : ∀ x, layerEdges (inside R u) (actualLabel R u) 1 x+actualLabel R u x ≤
      layerEdges (inside R u) (actualLabel R u) 3 x+2)
    (low : layerCard (actualLabel R u) 1≤3)
    (hq : (qSet R u C.z v).card=2)
    (hrRev : ∀ q : RootBlack R C.z, actualLabel R C.z q=1 ∨ actualLabel R C.z q=2 ∨ actualLabel R C.z q=3)
    (rowsRev : ∀ x, layerEdges (inside R C.z) (actualLabel R C.z) 1 x+actualLabel R C.z x ≤
      layerEdges (inside R C.z) (actualLabel R C.z) 3 x+2) :
    ActualKind R C.z v .p5 := by
  classical
  let z := C.z
  have hzv : R z v := C.roots.2.2.1
  have hmu := actual_p6_mu_reverse_orientation R u v C huv
  obtain ⟨m8,rev0⟩ := actual_p6_q2_reverse_mu_eight R u v C sym irr tri h9 h8 hcap h36 huv hr rows low hq hrRev rowsRev hmu
  have eight : q2Mu R z v=8 := (q2Mu_symm R z v sym).trans m8
  obtain ⟨E,hL,hR,a,b,k,hab,ha,hb,desc,kind,red⟩ :=
    R39EightMaster.actual_eight_edge_only_three R z v h36 hzv sym irr tri h9 h8 hcap eight
  have uR : u∈side R v z := Finset.mem_erase.mpr ⟨C.roots.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(sym _ _).mp huv⟩⟩
  have iso (x : V) (hx : x∈side R z v) : ¬R x u := by
    intro H
    obtain ⟨h1,h2⟩ := Finset.mem_erase.mp hx
    exact h1 (C.roots.2.2.2 x ((sym _ _).mp H) (Finset.mem_filter.mp h2).2)
  rcases kind with K|K|K
  · subst k
    obtain ⟨j,hj⟩ := (hR u).mp uR
    obtain ⟨i,hi⟩ := (p4_no_isolate a b desc).2 j
    exact (iso (E (i,false)) ((hL _).mpr ⟨i,rfl⟩) (hj ▸ (red _ _).mpr (by
      simpa [Adj,R39StarSlot.M] using hi))).elim
  · subst k
    exact ⟨E,hL,hR,a,b,hab,ha,hb,desc,red⟩
  · subst k
    have whole : ActualKind R z v .p6 := ⟨E,hL,hR,a,b,hab,ha,hb,desc,red⟩
    obtain ⟨B⟩ := actual_p6_capacity_input R z v sym irr tri h9 h8 hzv whole
    have same : B.z=u := by
      by_contra H
      have huZ : u∈resid R z B.z := Finset.mem_filter.mpr ⟨Finset.mem_univ _,C.roots.1,(fun e => H e.symm),
        (fun h => C.roots.2.1 ((sym _ _).mp h)),
        fun h => tri B.z u v h huv ((sym _ _).mp B.roots.2.2.1)⟩
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<(tag R (side R z v) u).card by
        exact actual_P56_tag_positive R B.setup u huZ)
      exact iso x (Finset.mem_filter.mp hx).1 ((sym _ _).mp (Finset.mem_filter.mp hx).2)
    obtain ⟨_,m38,_,_,_⟩ := actual_p6_q2_ten_doubles R u v C sym irr tri h9 h8 hcap h36 huv hr low hq
    have swap : resid R z B.z=resid R u C.z := by
      rw [same]
      ext x
      simp only [resid,Finset.mem_filter,Finset.mem_univ,true_and]
      change (x≠C.z ∧ x≠u ∧ ¬R C.z x ∧ ¬R u x) ↔ _
      tauto
    change (qSet R z u v).card=0 at rev0
    exact (actual_p6_qzero_impossible R z v B sym irr tri h9 h8 hcap h36 hzv
      (by rw [swap,m38]; decide) (by rwa [same])).elim

#print axioms actual_p6_q2_forces_reverse_p5
end R39DoubleLedger



