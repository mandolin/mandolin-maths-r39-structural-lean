module
public import R39Q2ActualW4
public import R39MuMaster
@[expose] public section

open scoped BigOperators
namespace R39DoubleLedger
open R39P56Tags R39P56Support R39P56Root R39P56Singleton R39SelectedRoot
open R39LayerThree R39StarTop R39RootActual R39CrossActual R39RootBudget R39Skeleton
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_p6_q2_reverse_mu_eight (u v : V) (C : ActualP6Capacity R u v)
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
      layerEdges (inside R C.z) (actualLabel R C.z) 3 x+2) (hmu : q2Mu R v u=8) :
    q2Mu R v C.z=8 ∧ (qSet R C.z u v).card=0 := by
  classical
  let z := C.z
  let U : RootBlack R z := ⟨u,C.roots.1,C.roots.2.1⟩
  let Z : RootBlack R u := ⟨z,C.roots.1.symm,fun h => C.roots.2.1 ((sym _ _).mp h)⟩
  have huz : ¬R u z := C.roots.2.1
  have hzu : ¬R z u := fun H => huz ((sym _ _).mp H)
  have hzv : R z v := C.roots.2.2.1
  have uniq : ∀ x, R u x → R z x → x=v := C.roots.2.2.2
  have reg (x : V) : (Finset.univ.filter (fun y : V => R y x)).card=8 := by
    have H : Finset.univ.filter (fun y : V => R y x)=Finset.univ.filter (R x) := by
      ext y; simp only [Finset.mem_filter,Finset.mem_univ,true_and]; exact sym _ _
    rw [H,h8]
  have one (a b : V) (B : RootBlack R a) (hi : B.val=b)
      (ha : R a v) (hb : R b v) (hu : ∀ x, R a x → R b x → x=v) :
      actualLabel R a B=1 := by
    have H : (rootRed R a).filter (fun x => R x B.val)={v} := by
      ext x
      simp only [rootRed,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,hi]
      exact ⟨fun h => hu x h.1 ((sym _ _).mp h.2),fun h => h.symm ▸ ⟨ha,(sym _ _).mp hb⟩⟩
    change ((rootRed R a).filter (fun x => R x B.val)).card=1
    rw [H,Finset.card_singleton]
  have oneU := one z u U rfl hzv huv (fun x a b => uniq x b a)
  have oneZ := one u z Z rfl huv hzv uniq
  obtain ⟨_,m38,_,_,_⟩ := actual_p6_q2_ten_doubles R u v C sym irr tri h9 h8 hcap h36 huv hr low hq
  have swap : resid R z u=resid R u z := by
    ext x
    simp only [resid,Finset.mem_filter,Finset.mem_univ,true_and]
    tauto
  have mRev : R39P56RootEntry.edgeCount R (resid R z u)=38 := swap.symm ▸ m38
  have mar := (actual_margin_z R z U sym irr tri h36 reg hrRev oneU).2
  change (R39P56RootEntry.edgeCount R (resid R z u):ℤ)=37+eps (inside R z) (actualLabel R z) U at mar
  rw [mRev] at mar
  have epU : eps (inside R z) (actualLabel R z) U=1 := by omega
  obtain ⟨epZ,_,r,s,nrs,hQ,tr,ts,_,_,_,_,_,_,remain⟩ :=
    actual_p6_q2_eight R u v C sym irr tri h9 h8 hcap h36 huv hr rows low hq
  have original : r.val∈qSet R u C.z v := by simp [hQ]
  have noZR : ¬R z r.val := (Finset.mem_filter.mp (Finset.mem_filter.mp original).1).2.2.2.2
  have forward := actual_black_w4_affine R u z v huz U rfl sym irr tri huv hzv uniq h8 hrRev oneU epU
  have reverse := actual_black_w4_affine R z u v hzu Z rfl sym irr tri hzv huv (fun x a b => uniq x b a) h8 hr oneZ epZ
  have zero : (∑ q : {q : RootBlack R u // R z q.val}, eps (inside R u) (actualLabel R u) q.val)=0 := by
    apply Finset.sum_eq_zero
    intro q _
    refine remain q.val ?_ ?_
    · intro H
      have HH : q.val.val=z := congrArg Subtype.val H
      exact irr z (by simpa only [HH] using q.property)
    · intro H
      have HH : q.val.val=r.val := congrArg Subtype.val H
      exact noZR (by simpa only [HH] using q.property)
  have pos : 0≤∑ q : {q : RootBlack R z // R u q.val}, eps (inside R z) (actualLabel R z) q.val := by
    apply Finset.sum_nonneg
    intro q _
    unfold eps
    have H := rowsRev q.val
    change layerEdges (inside R z) (actualLabel R z) 1 q.val+actualLabel R z q.val≤
      layerEdges (inside R z) (actualLabel R z) 3 q.val+2 at H
    omega
  have hlow : 8≤q2Mu R v z := R39MuMaster.actual_mu_at_least_eight R v z h36 ((sym _ _).mp hzv)
    sym irr tri h9 h8 hcap
  have same := Fintype.card_congr (actual_w4_reverse R sym u z)
  rw [zero,hmu] at reverse
  have H : q2Mu R v z=8 := by omega
  exact ⟨H,(actual_p6_q2_reverse_zero R u v C sym irr tri h9 h8 hcap h36 huv hr rows low hq hrRev rowsRev).1⟩

#print axioms actual_p6_q2_reverse_mu_eight
end R39DoubleLedger

