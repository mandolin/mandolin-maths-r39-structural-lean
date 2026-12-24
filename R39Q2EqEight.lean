module
public import R39Q2MissingT
public import R39P6Q2XOne
@[expose] public section

open scoped BigOperators
namespace R39DoubleLedger
open R39P56Tags R39P56Support R39P56Root R39P56Singleton R39SelectedRoot
open R39LayerThree R39StarTop R39RootActual R39CrossActual R39RootBudget R39Skeleton
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem q2_sum_two_saturated {W : Type} [Fintype W] (f : W → ℤ) (a b : W)
    (hn : a≠b) (ha : 1≤f a) (hb : 1≤f b) (hp : ∀ x, 0≤f x)
    (hs : (∑ x, f x)=2) : f a=1 ∧ f b=1 ∧ ∀ x, x≠a → x≠b → f x=0 := by
  classical
  have h2 : (∑ x∈({a,b}:Finset W),f x)≤∑ x,f x := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun x _ _ => hp x)
  have Ham : a∉({b}:Finset W) := by simp [hn]
  rw [Finset.sum_insert Ham,Finset.sum_singleton] at h2
  refine ⟨by omega,by omega,?_⟩
  intro x xa xb
  have h3 : (∑ z∈({x,a,b}:Finset W),f z)≤∑ z,f z := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun z _ _ => hp z)
  have hxm : x∉({a,b}:Finset W) := by simp [xa,xb]
  have ham : a∉({b}:Finset W) := by simp [hn]
  rw [Finset.sum_insert hxm,Finset.sum_insert ham,Finset.sum_singleton] at h3
  have H := hp x
  omega

theorem actual_p6_q2_eight (u v : V) (C : ActualP6Capacity R u v)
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
    let z : RootBlack R u := ⟨C.z,C.roots.1.symm,fun h => C.roots.2.1 ((sym _ _).mp h)⟩
    let P := left R u v
    let l := actualLabel R u
    let E := inside R u
    eps E l z=1 ∧ layerEdges E l 3 z=0 ∧
    ∃ r s : RootBlack R u, r≠s ∧ qSet R u C.z v={r.val,s.val} ∧
      tag R P r.val={C.E (some C.k,false)} ∧ tag R P s.val={C.E (some C.j,false)} ∧
      R r.val s.val ∧ R s.val (C.E (some C.i,true)) ∧ R r.val (C.E (some C.j,true)) ∧
      eps E l r=1 ∧ layerEdges E l 3 r=1 ∧ layerEdges E l 3 s=0 ∧
      ∀ x, x≠z → x≠r → eps E l x=0 := by
  classical
  dsimp only
  let z : RootBlack R u := ⟨C.z,C.roots.1.symm,fun h => C.roots.2.1 ((sym _ _).mp h)⟩
  let P := left R u v
  let Z := resid R u C.z
  let T := block R u C.z v
  let E := inside R u
  let l := actualLabel R u
  obtain ⟨_,_,ez,dz,a,b,p,q,w,nab,npq,hQ,ta,tb,hW,hTmpl⟩ :=
    actual_p6_q2_ten_doubles R u v C sym irr tri h9 h8 hcap h36 huv hr low hq
  have hT := (actual_single_root_T_exact R u C.z v C.roots.1 sym tri h8 huv C.roots.2.2.1).2
  obtain ⟨_,ho⟩ := actual_p6_ten_missing_t R u v C hT a b p q w nab npq hQ ta tb hW hTmpl
  have ori : ∃ a b : V, a≠b ∧ qSet R u C.z v={a,b} ∧
      tag R P a={C.E (some C.k,false)} ∧ tag R P b={C.E (some C.j,false)} := by
    rcases ho with ⟨hp,hq⟩|⟨hp,hq⟩
    · exact ⟨a,b,nab,hQ,ta.trans (congrArg (fun x => ({x}:Finset V)) hp),
          tb.trans (congrArg (fun x => ({x}:Finset V)) hq)⟩
    · exact ⟨b,a,nab.symm,hQ.trans (Finset.pair_comm _ _),
          tb.trans (congrArg (fun x => ({x}:Finset V)) hp),
          ta.trans (congrArg (fun x => ({x}:Finset V)) hq)⟩
  obtain ⟨a,b,nab,hQ,ta,tb⟩ := ori
  have hA : a∈qSet R u C.z v := by simp [hQ]
  have hB : b∈qSet R u C.z v := by simp [hQ]
  let RB (x : V) (hx : x∈Z) : RootBlack R u :=
    ⟨x,(Finset.mem_filter.mp hx).2.1,fun H => (Finset.mem_filter.mp hx).2.2.2.1 ((sym _ _).mp H)⟩
  let r := RB a (Finset.mem_filter.mp hA).1
  let s := RB b (Finset.mem_filter.mp hB).1
  have hrs : r≠s := fun h => nab (congrArg Subtype.val h)
  have rZ : r≠z := fun h => (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2.2.1 (congrArg Subtype.val h)
  have sZ : s≠z := fun h => (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2.2.1 (congrArg Subtype.val h)
  obtain ⟨redRS,redS6,redRJ⟩ := actual_p6_missing_t_four_forces R u v C h8 huv a b hA hB ta tb
  have X := actual_p6_q2_X1_exact R u v C sym irr huv low a b hA hB nab
  have noir (x : V) (hx : x∈Z) : ¬R x C.z := fun h => (Finset.mem_filter.mp hx).2.2.2.2 ((sym _ _).mp h)
  have az := noir a (Finset.mem_filter.mp hA).1
  have bz := noir b (Finset.mem_filter.mp hB).1
  have h1r : layerEdges E l 1 r=1 := by
    rw [d1_equals_single_layer_filter R u r sym,X]
    change (({C.z,a,b}:Finset V).filter (R a)).card=1
    simp [Finset.filter_insert,Finset.filter_singleton,az,irr,redRS]
  have h1s : layerEdges E l 1 s=1 := by
    rw [d1_equals_single_layer_filter R u s sym,X]
    change (({C.z,a,b}:Finset V).filter (R b)).card=1
    simp [Finset.filter_insert,Finset.filter_singleton,bz,irr,(sym _ _).mp redRS]
  have yT : C.E (some C.j,true)∈T := (C.T _).mpr ⟨C.j,rfl⟩
  let y := RB (C.E (some C.j,true)) (Finset.mem_filter.mp yT).1
  have lab (x : RootBlack R u) : label R u x.val=l x := by
    apply congrArg Finset.card
    ext k
    simp [rootRed,sym x.val k]
  have oneR : l r=1 := by
    rw [←lab]
    change label R u a=1
    rw [label_split R u v a huv,ta,Finset.card_singleton,if_neg (fun h => (Finset.mem_filter.mp hA).2.1 ((sym _ _).mp h))]
  have oneS : l s=1 := by
    rw [←lab]
    change label R u b=1
    rw [label_split R u v b huv,tb,Finset.card_singleton,if_neg (fun h => (Finset.mem_filter.mp hB).2.1 ((sym _ _).mp h))]
  have threeY : l y=3 := by
    rw [←lab]
    change label R u (C.E (some C.j,true))=3
    have pp : C.E (some C.i,false)≠C.E (some C.j,false) := by
      intro H
      have pp := congrArg (fun w : R39MuNames.Vert => w.1) (C.E.injective H)
      exact C.ids.1 (Option.some.inj pp)
    have d : tag R (left R u v) (C.E (some C.j,true))={C.E (some C.i,false),C.E (some C.j,false)} := C.double1
    rw [label_split R u v _ huv,d,Finset.card_pair pp,
      if_pos ((sym _ _).mpr (Finset.mem_filter.mp yT).2)]
  have dR : 1≤layerEdges E l 3 r := by
    apply Finset.card_pos.mpr
    exact ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(sym _ _).mp redRJ,threeY⟩⟩
  have reg (x : V) : (Finset.univ.filter (fun y : V => R y x)).card=8 := by simpa [sym _ x] using h8 x
  have l1 : layerCard l 1=3 := by
    change layerCard (actualLabel R u) 1=3
    rw [←standalone_single_layer R u sym,X]
    have na := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2.2.1
    have nb := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2.2.1
    simp [Finset.card_insert_of_notMem,na.symm,nb.symm,nab]
  have l3 : layerCard l 3=5 := by
    have H := actual_layer_three_eq_singles_add_two R u sym irr tri reg h36 hr
    rw [l1] at H
    exact H
  have allE := eps_total_at_three E l (fun x y => sym x.val y.val)
    (actual_root_black_card R u h36 (irr u) (reg u)) (actual_root_label_total R u sym irr tri reg)
    (actual_degree_add_label R u sym reg) l1 l3
  have non (x : RootBlack R u) : 0≤eps E l x := by unfold eps; have H := rows x; change layerEdges E l 1 x+l x≤layerEdges E l 3 x+2 at H; omega
  have rpos : 1≤eps E l r := by unfold eps; omega
  change eps E l z=1 at ez
  change layerEdges E l 3 z=0 at dz
  obtain ⟨_,er,other⟩ := q2_sum_two_saturated (eps E l) z r rZ.symm (by omega : 1≤eps E l z) rpos non allE
  have es := other s sZ hrs.symm
  have d3r : layerEdges E l 3 r=1 := by unfold eps at er; omega
  have d3s : layerEdges E l 3 s=0 := by unfold eps at es; omega
  exact ⟨ez,dz,r,s,hrs,hQ,ta,tb,redRS,redS6,redRJ,er,d3r,d3s,other⟩

#print axioms actual_p6_q2_eight
end R39DoubleLedger

