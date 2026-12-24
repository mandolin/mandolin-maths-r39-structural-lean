module
public import R39Q2TripleNames
@[expose] public section

namespace R39DoubleLedger
open R39P56Tags R39P56Support R39P56Root R39P56Singleton R39SelectedRoot
open R39LayerThree R39StarTop R39RootActual R39CrossActual R39RootBudget R39Skeleton
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_p6_q2_triple_names (u v : V) (C : ActualP6Capacity R u v)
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
    (hq : (qSet R u C.z v).card=2) :
    let Z := resid R u C.z
    let P := left R u v
    ∃ w0 w1 w2 : V,
      w0≠w1 ∧ w0≠w2 ∧ w1≠w2 ∧
      R w0 (C.E (some C.k,true)) ∧ R w1 (C.E (some C.j,true)) ∧ R w2 (C.E (some C.j,true)) ∧
      (∀ w∈({w0,w1,w2}:Finset V), w∈Z ∧ ¬R v w ∧ (tag R P w).card=3) := by
  classical
  dsimp only
  let z : RootBlack R u := ⟨C.z,C.roots.1.symm,fun h => C.roots.2.1 ((sym _ _).mp h)⟩
  let Z := resid R u C.z
  let P := left R u v
  let T := block R u C.z v
  let l := actualLabel R u
  let E := inside R u
  obtain ⟨ez,dz,r,s,nrs,hQ,tr,ts,redRS,redS6,redRY,er,dr,ds,rest⟩ :=
    actual_p6_q2_eight R u v C sym irr tri h9 h8 hcap h36 huv hr rows low hq
  have hR : r.val∈qSet R u C.z v := by simp [hQ]
  have hS : s.val∈qSet R u C.z v := by simp [hQ]
  have rz : r≠z := fun h => (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).2.2.1 (congrArg Subtype.val h)
  have sz : s≠z := fun h => (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2.2.1 (congrArg Subtype.val h)
  have hn : r.val≠s.val := fun H => nrs (Subtype.ext H)
  have X := actual_p6_q2_X1_exact R u v C sym irr huv low r.val s.val hR hS hn
  have lab (x : RootBlack R u) : label R u x.val=l x := by
    apply congrArg Finset.card
    ext k
    simp [rootRed,sym x.val k]
  have X1 : layer l 1={z,r,s} := by
    ext x
    simp only [layer,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    rw [←lab]
    have hx : label R u x.val=1 ↔ x.val∈singleLayer R u := by
      have hnX : ¬R u x.val := fun h => x.property.2 ((sym _ _).mp h)
      simp [singleLayer,x.property.1,hnX]
    rw [hx,X]
    simp only [Finset.mem_insert,Finset.mem_singleton]
    exact ⟨fun H => H.elim (fun h => Or.inl (Subtype.ext h))
      (fun H => H.elim (fun h => Or.inr (Or.inl (Subtype.ext h))) (fun h => Or.inr (Or.inr (Subtype.ext h)))),
      fun H => H.elim (fun h => Or.inl (congrArg Subtype.val h))
        (fun H => H.elim (fun h => Or.inr (Or.inl (congrArg Subtype.val h))) (fun h => Or.inr (Or.inr (congrArg Subtype.val h))))⟩
  let RB (x : V) (hx : x∈Z) : RootBlack R u :=
    ⟨x,(Finset.mem_filter.mp hx).2.1,fun H => (Finset.mem_filter.mp hx).2.2.2.1 ((sym _ _).mp H)⟩
  have yT : C.E (some C.j,true)∈T := (C.T _).mpr ⟨C.j,rfl⟩
  have dT : C.E (some C.k,true)∈T := (C.T _).mpr ⟨C.k,rfl⟩
  let y := RB (C.E (some C.j,true)) (Finset.mem_filter.mp yT).1
  let d := RB (C.E (some C.k,true)) (Finset.mem_filter.mp dT).1
  have hne (i j : Fin 6) (h : i≠j) : C.E (some i,false)≠C.E (some j,false) := by
    intro H
    exact h (Option.some.inj (congrArg (fun a : R39MuNames.Vert => a.1) (C.E.injective H)))
  have dbl (x : RootBlack R u) (hx : x.val∈T) (h2 : (tag R P x.val).card=2) : l x=3 := by
    rw [←lab,label_split R u v _ huv]
    change (tag R P x.val).card + (if R x.val v then 1 else 0)=3
    rw [h2,if_pos ((sym _ _).mpr (Finset.mem_filter.mp hx).2)]
  have hy : l y=3 := dbl y yT (by change (tag R (side R u v) (C.E (some C.j,true))).card=2; rw [C.double1,Finset.card_pair (hne _ _ C.ids.1)])
  have hd : l d=3 := dbl d dT (by change (tag R (side R u v) (C.E (some C.k,true))).card=2; rw [C.double2,Finset.card_pair (hne _ _ C.ids.2.2)])
  have nd : y≠d := fun H => C.ids.2.2 (Option.some.inj
    (congrArg (fun a : R39MuNames.Vert => a.1) (C.E.injective (congrArg Subtype.val H))))
  have blk := (actual_single_root_T_exact R u C.z v C.roots.1 sym tri h8 huv C.roots.2.2.1).2
  have noYD : ¬E y d := blk _ yT _ dT
  have reg (x : V) : (Finset.univ.filter (fun a : V => R a x)).card=8 := by simpa [sym _ x] using h8 x
  have l1 : layerCard l 1=3 := by
    change (layer l 1).card=3
    rw [X1]
    simp [Finset.card_insert_of_notMem,rz.symm,sz.symm,nrs]
  have l3 : layerCard l 3=5 := by
    have H := actual_layer_three_eq_singles_add_two R u sym irr tri reg h36 hr
    rw [l1] at H
    exact H
  obtain ⟨_,w0,w1,w2,ny,ndd,n12,n01,n02,n0y,n0d,n1y,n1d,n2y,n2d,roster⟩ :=
    q2_name_triples E l z r s y d (fun x w => sym x.val w.val) (fun x => irr x.val) (by have he : (fun a b : RootBlack R u => Subtype.instDecidableEq a b) = (fun a b : RootBlack R u => LinearOrder.toDecidableEq a b) := Subsingleton.elim _ _; rw [← he]; exact X1) rz sz nrs dz dr ds hy hd nd noYD redRY l3 rest
  have e0 : w0∈(layer l 3).filter (fun x => E x d) := by rw [ndd]; simp
  have e1 : w1∈(layer l 3).filter (fun x => E x y) := by rw [ny]; simp
  have e2 : w2∈(layer l 3).filter (fun x => E x y) := by rw [ny]; simp
  have actual (x : RootBlack R u) (hx : x∈layer l 3) (hxy : x≠y) (hxd : x≠d) :
      x.val∈Z ∧ ¬R v x.val ∧ (tag R P x.val).card=3 := by
    have x3 := (Finset.mem_filter.mp hx).2
    have hz1 : l z=1 := (Finset.mem_filter.mp (show z∈layer l 1 by rw [X1]; simp)).2
    have nxz : x.val≠C.z := fun H => by
      have XZ : x=z := Subtype.ext H
      rw [XZ,hz1] at x3
      omega
    have nxzR : ¬R C.z x.val := by
      intro H
      have hx' : x∈(layer l 3).filter (fun a => E a z) := Finset.mem_filter.mpr ⟨hx,(sym _ _).mp H⟩
      have dz0 : layerEdges E l 3 z=0 := dz
      rw [layerEdges_as_filter E l 3 z] at dz0
      exact (Finset.card_eq_zero.mp dz0 ▸ hx' : x∈(∅ : Finset (RootBlack R u))) |> Finset.notMem_empty x
    have xZ : x.val∈Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.property.1,nxz,
      fun H => x.property.2 ((sym _ _).mp H),nxzR⟩
    have nv : ¬R v x.val := by
      intro H
      have xt : x.val∈T := Finset.mem_filter.mpr ⟨xZ,H⟩
      obtain ⟨i,hi⟩ := (C.T _).mp xt
      have ij : i≠C.j := fun e => hxy (Subtype.ext (by simpa [e] using hi.symm))
      have ik : i≠C.k := fun e => hxd (Subtype.ext (by simpa [e] using hi.symm))
      have tag1 : tag R P x.val={C.E (some i,false)} := hi ▸ C.singles i ij ik
      have L := label_split R u v x.val huv
      change label R u x.val=(tag R P x.val).card+(if R x.val v then 1 else 0) at L
      rw [lab,x3,tag1,Finset.card_singleton,if_pos ((sym _ _).mp H)] at L
      omega
    have L := label_split R u v x.val huv
    change label R u x.val=(tag R P x.val).card+(if R x.val v then 1 else 0) at L
    rw [lab,x3,if_neg (fun h => nv ((sym _ _).mp h)),Nat.add_zero] at L
    exact ⟨xZ,nv,L.symm⟩
  refine ⟨w0.val,w1.val,w2.val,fun h => n01 (Subtype.ext h),fun h => n02 (Subtype.ext h),
    fun h => n12 (Subtype.ext h),(Finset.mem_filter.mp e0).2,(Finset.mem_filter.mp e1).2,(Finset.mem_filter.mp e2).2,?_⟩
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact actual w0 (Finset.mem_filter.mp e0).1 n0y n0d
  · exact actual w1 (Finset.mem_filter.mp e1).1 n1y n1d
  · exact actual w2 (Finset.mem_filter.mp e2).1 n2y n2d

#print axioms actual_p6_q2_triple_names
end R39DoubleLedger

