module
public import R39P5ActualQZero
public import R39P6ActualLedger
@[expose] public section

namespace R39SelectedRoot
open R39StarTop R39P56Root R39P56Tags R39P56Support R39P56Singleton R39P56RootEntry
open R39LowClassification R39MuNames R39LayerThree R39RootBudget R39RootActual R39CrossActual
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_p5_capacity_T_four (u v : V) (P : ActualP5Capacity R u v) :
    ((block R u P.z v).filter (fun x => (tag R (left R u v) x).card=1)).card=4 := by
  classical
  let S := (Finset.univ : Finset (Fin 6)).erase P.i |>.erase P.j
  let em : Fin 6 ↪ V := ⟨fun x => P.E (some x,true),fun i j h =>
    Option.some.inj (congrArg Prod.fst (P.E.injective h))⟩
  have A : S.map em=(block R u P.z v).filter (fun x => (tag R (left R u v) x).card=1) := by
    ext x
    constructor
    · intro hx
      obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hx
      have hj := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hK := (Finset.mem_erase.mp hk).1
      exact Finset.mem_filter.mpr ⟨(P.T _).mpr ⟨k,rfl⟩,by
        change (tag R (side R u v) (P.E (some k,true))).card=1
        rw [P.singles _ hj hK,Finset.card_singleton]⟩
    · intro hx
      obtain ⟨ht,hTag⟩ := Finset.mem_filter.mp hx
      obtain ⟨k,rfl⟩ := (P.T _).mp ht
      have hN (i j : Slot) (hn : i≠j) : P.E (i,false)≠P.E (j,false) :=
        fun H => hn (congrArg Prod.fst (P.E.injective H))
      have pq : P.p≠P.q := by
        obtain ⟨hp,hq,_⟩|⟨hp,hq,_⟩ := P.path_slots <;> simp [hp,hq]
      have qt : P.q≠P.t := by
        obtain ⟨_,hq,ht⟩|⟨_,hq,ht⟩ := P.path_slots <;> simp [hq,ht,P.ij]
      have hj : k≠P.i := by
        intro H
        subst k
        change (tag R (side R u v) (P.E (some P.i,true))).card=1 at hTag
        rw [P.double1,Finset.card_pair (hN _ _ pq)] at hTag
        omega
      have hk : k≠P.j := by
        intro H
        subst k
        change (tag R (side R u v) (P.E (some P.j,true))).card=1 at hTag
        rw [P.double2,Finset.card_pair (hN _ _ qt)] at hTag
        omega
      refine Finset.mem_map.mpr ⟨k,?_ ,rfl⟩
      simp [S,hj,hk]
  have hmem : P.j∈(Finset.univ : Finset (Fin 6)).erase P.i := by simp [P.ij.symm]
  have h1 := Finset.card_erase_add_one (Finset.mem_univ P.i)
  rw [Finset.card_univ,Fintype.card_fin] at h1
  have h2 := Finset.card_erase_add_one hmem
  change S.card+1=_ at h2
  rw [←A,Finset.card_map]
  omega

theorem actual_p5_ledger (u v : V) (P : ActualP5Capacity R u v)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (hcap : ∀ x y, x≠y → ¬R x y → (Finset.univ.filter (fun z => R x z ∧ R y z)).card≤3)
    (h36 : Fintype.card V=36) (huv : R u v)
    (hr : ∀ q : RootBlack R u, actualLabel R u q=1 ∨ actualLabel R u q=2 ∨ actualLabel R u q=3) :
    let z : RootBlack R u := ⟨P.z,P.roots.1.symm,fun h => P.roots.2.1 ((sym _ _).mp h)⟩
    let q := (qSet R u P.z v).card
    let m := edgeCount R (resid R u P.z)
    let D := ((resid R u P.z).filter (fun x => (tag R (left R u v) x).card=2)).card
    let d1 := layerEdges (inside R u) (actualLabel R u) 1 z
    let d3 := layerEdges (inside R u) (actualLabel R u) 3 z
    layerCard (actualLabel R u) 1=1+d1+q ∧ D=m-24-2*q ∧ m+d1=38+d3 ∧
    (m : ℤ)=37+eps (inside R u) (actualLabel R u) z := by
  dsimp only
  let z : RootBlack R u := ⟨P.z,P.roots.1.symm,fun h => P.roots.2.1 ((sym _ _).mp h)⟩
  have Eq := actual_equation7_qD R u P.z v P.roots.1 P.roots.2.1 sym irr tri h36 h8 h9
    huv P.roots.2.2.1 P.roots.2.2.2 hcap (actual_p5_capacity_T_four R u v P)
  dsimp only at Eq
  rw [standalone_single_layer R u sym,←d1_equals_single_layer_filter R u z sym] at Eq
  have hz1 : actualLabel R u z=1 := by
    have E : (rootRed R u).filter (fun x => R x z.val)={v} := by
      ext x
      simp only [rootRed,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact ⟨fun h => P.roots.2.2.2 x h.1 ((sym _ _).mp h.2),
         by rintro rfl; exact ⟨huv,(sym _ _).mp P.roots.2.2.1⟩⟩
    unfold actualLabel
    rw [E,Finset.card_singleton]
  have reg (x : V) : (Finset.univ.filter (fun y : V => R y x)).card=8 := by
    simpa only [sym x] using h8 x
  have M := actual_margin_z R u z sym irr tri h36 reg hr hz1
  dsimp only at M
  exact ⟨Eq.1,Eq.2,M.1,M.2⟩

theorem actual_p5_q_cases (u v : V) (P : ActualP5Capacity R u v)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (hcap : ∀ x y, x≠y → ¬R x y → (Finset.univ.filter (fun z => R x z ∧ R y z)).card≤3)
    (h36 : Fintype.card V=36) (huv : R u v)
    (hr : ∀ q : RootBlack R u, actualLabel R u q=1 ∨ actualLabel R u q=2 ∨ actualLabel R u q=3)
    (rows : ∀ x, layerEdges (inside R u) (actualLabel R u) 1 x+actualLabel R u x≤
      layerEdges (inside R u) (actualLabel R u) 3 x+2)
    (h37 : 37≤edgeCount R (resid R u P.z)) :
    let q := (qSet R u P.z v).card
    let D := ((resid R u P.z).filter (fun x => (tag R (left R u v) x).card=2)).card
    (q=1 ∧ 11≤D) ∨ (q=2 ∧ 9≤D) := by
  dsimp only
  let z : RootBlack R u := ⟨P.z,P.roots.1.symm,fun h => P.roots.2.1 ((sym _ _).mp h)⟩
  let q := (qSet R u P.z v).card
  let m := edgeCount R (resid R u P.z)
  let D := ((resid R u P.z).filter (fun x => (tag R (left R u v) x).card=2)).card
  let E := inside R u
  let l := actualLabel R u
  let d1 := layerEdges E l 1 z
  let d3 := layerEdges E l 3 z
  have eq := actual_p5_ledger R u v P sym irr tri h9 h8 hcap h36 huv hr
  change layerCard l 1=1+d1+q ∧ D=m-24-2*q ∧ m+d1=38+d3 ∧
    (m:ℤ)=37+eps E l z at eq
  obtain ⟨b,d,marg,ee⟩ := eq
  have reg (x : V) : (Finset.univ.filter (fun y : V => R y x)).card=8 := by
    simpa only [sym x] using h8 x
  have h27 := actual_root_black_card R u h36 (irr _) (reg u)
  have h56 := actual_root_label_total R u sym irr tri reg
  have deg := actual_degree_add_label R u sym reg
  have sy (a b : RootBlack R u) : E a b ↔ E b a := sym _ _
  have lc := actual_root_singletons_le_four E l sy hr h27 h56 deg rows
  have q3 : q≠3 := by
    intro h
    have h4 : layerCard l 1=4 := by omega
    have sat := (actual_root_saturation E l sy hr h27 h56 deg rows h4).2.2 z
    change d3+2=d1+l z at sat
    have label1 : l z=1 := by
      have E : (rootRed R u).filter (fun x => R x z.val)={v} := by
        ext x
        simp only [rootRed,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
        exact ⟨fun h => P.roots.2.2.2 x h.1 ((sym _ _).mp h.2),
          by rintro rfl; exact ⟨huv,(sym _ _).mp P.roots.2.2.1⟩⟩
      change ((rootRed R u).filter (fun x => R x z.val)).card=1
      rw [E,Finset.card_singleton]
    omega
  have q0 : q≠0 := actual_p5_qzero_impossible R u v P sym irr tri h9 h8 hcap h36 huv h37
  change 37≤m at h37
  change (q=1 ∧ 11≤D) ∨ (q=2 ∧ 9≤D)
  omega

#print axioms actual_p5_q_cases
end R39SelectedRoot
