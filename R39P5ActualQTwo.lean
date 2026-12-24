module
public import R39P5Q2EndTemplate
public import R39P5Q2ForceHits
@[expose] public section

namespace R39DoubleLedger
open R39P56Tags R39P56Support R39P56Root R39P56Singleton R39SelectedRoot
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_p5_q2_impossible (u v : V) (C : ActualP5Capacity R u v)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8) (huv : R u v)
    (hcap : ∀ a b, a≠b → ¬R a b → (Finset.univ.filter (fun x => R a x ∧ R b x)).card≤3)
    (hQ : (qSet R u C.z v).card=2)
    (hD : 9≤(doubles R (left R u v) (resid R u C.z)).card) : False := by
  classical
  let P := left R u v
  let Z := resid R u C.z
  let T := block R u C.z v
  let S := C.setup
  obtain ⟨r,s,p,q,m,y,d,nrs,npq,hq,tr,ts,hm,hy,ty,hd,td,hB,hA,dis,full⟩ :=
    actual_p5_q2_endpoint_template R u v C sym irr tri h8 huv hcap hQ hD
  let A := q2Wings R u C.z v p
  let B := q2Wings R u C.z v q
  let W := q2Leaves R u C.z v
  let L := q2LeafSupport R u C.z v m
  let f := q2LeafTag R P
  change B.card=3 at hB
  change L∪A=W at full
  have hW : W.card=4 := actual_p5_capacity_T_four R u v C
  have hR : r∈qSet R u C.z v := by simp [hq]
  have hS : s∈qSet R u C.z v := by simp [hq]
  have rz := (Finset.mem_filter.mp hR).1
  have sz := (Finset.mem_filter.mp hS).1
  have yz := (Finset.mem_filter.mp hy).1
  have dz := (Finset.mem_filter.mp hd).1
  have hT := (actual_single_root_T_exact R u C.z v C.roots.1 sym tri h8 huv C.roots.2.2.1).2
  have rs : R r s := actual_H_edge_red R S r s p q rz sz npq tr ts ⟨d,dz,td⟩
  have ph : p∈tag R P r := tr.symm ▸ Finset.mem_singleton_self _
  have qh : q∈tag R P s := ts.symm ▸ Finset.mem_singleton_self _
  have p_red : R r p := (Finset.mem_filter.mp ph).2
  have pE : p∈P := (Finset.mem_filter.mp ph).1
  have mne (x k : V) (hx : x∈Z) (tx : tag R P x={k}) : m≠k := by
    intro e
    have H : k∈tag R P x := tx.symm ▸ Finset.mem_singleton_self _
    exact hm (e.symm ▸ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp H).1,x,hx,tx⟩)
  have nmp := mne r p rz tr
  have nmq := mne s q sz ts
  have leaf (x : V) (hx : x∈W) : x∈T ∧ x∈Z ∧ tag R P x={f x} := by
    obtain ⟨hxt,hc⟩ := Finset.mem_filter.mp hx
    exact ⟨hxt,(Finset.mem_filter.mp hxt).1,q2LeafTag_eq R hc⟩
  have subB : B⊆W := fun x hx => ((mem_q2Wings R u C.z v q x).mp hx).1
  have winL (x : V) (hx : x∈B) : x∈L :=
    (Finset.mem_union.mp (full.symm ▸ subB hx)).elim id
      (fun H => (Finset.disjoint_left.mp dis H hx).elim)
  have leafNe (x c : V) (hx : x∈W) (a : V) (ha : a∈qSet R u C.z v) (ta : tag R P a={c}) : c≠f x := by
    intro E
    obtain ⟨xt,xz,tx⟩ := leaf x hx
    have H := real_singleton_tag_injective R S a x c (Finset.mem_filter.mp ha).1 xz ta
      (tx.trans (congrArg (fun b : V => ({b}:Finset V)) E.symm))
    exact (Finset.mem_filter.mp ha).2.1 (H.symm ▸ (Finset.mem_filter.mp xt).2)
  have npleaf (x : V) (hx : x∈W) := leafNe x p hx r hR tr
  have nqleaf (x : V) (hx : x∈W) := leafNe x q hx s hS ts
  have nmleaf (x : V) (hx : x∈W) := mne x (f x) (leaf x hx).2.1 (leaf x hx).2.2
  have lf_inj (a b : V) (ha : a∈W) (hb : b∈W) (E : f a=f b) : a=b :=
    real_singleton_tag_injective R S a b _ (leaf a ha).2.1 (leaf b hb).2.1 (leaf a ha).2.2
      ((leaf b hb).2.2.trans (congrArg (fun x : V => ({x}:Finset V)) E.symm))
  have UQ (x : {x : V // x∈B}) : ∃ e, e∈Z ∧ tag R P e={q,f x.val} :=
    ((mem_q2Wings R u C.z v q x.val).mp x.property).2
  have UM (x : {x : V // x∈B}) : ∃ e, e∈Z ∧ tag R P e={m,f x.val} :=
    (q2_leaf_support_data R u C.z v m x.val (winL x.val x.property)).2.2.2
  choose g gz gt using UQ
  choose h hz ht using UM
  have red_g (x : {x : V // x∈B}) : R r (g x) := by
    have hx := subB x.property
    obtain ⟨xt,xz,tx⟩ := leaf x.val hx
    have sx := actual_q2Wing_red R u C.z v s q x.val S hS ts x.property
    have n : ¬R r x.val := fun H => tri r s x.val rs sx ((sym _ _).mp H)
    exact actual_p5_force_endpoint_hit R S T hT r x.val d (g x) p (f x.val) q rz xz dz (gz x)
      xt hd n tr tx (td.trans (Finset.pair_comm _ _)) (gt x) (npleaf _ hx) npq.symm (nqleaf _ hx)
  have red_h (x : {x : V // x∈B}) : R r (h x) := by
    have hx := subB x.property
    obtain ⟨xt,xz,tx⟩ := leaf x.val hx
    have sx := actual_q2Wing_red R u C.z v s q x.val S hS ts x.property
    have n : ¬R r x.val := fun H => tri r s x.val rs sx ((sym _ _).mp H)
    exact actual_p5_force_endpoint_hit R S T hT r x.val y (h x) p (f x.val) m rz xz yz (hz x)
      xt hy n tr tx ty (ht x) (npleaf _ hx) nmp (nmleaf _ hx)
  have injPair (a : V) (ha : ∀ x∈W,a≠f x) (funD : {x : V // x∈B} → V)
      (tagD : ∀ x, tag R P (funD x)={a,f x.val}) : Function.Injective funD := by
    intro x z eq
    apply Subtype.ext
    apply lf_inj x.val z.val (subB x.property) (subB z.property)
    by_contra nf
    exact fixed_pair_ne a (f x.val) (f z.val) (ha _ (subB x.property)).symm nf
      ((tagD x).symm.trans (eq.symm ▸ tagD z))
  let G := Finset.univ.map (⟨g,injPair q nqleaf g gt⟩ : {x : V // x∈B} ↪ V)
  let H := Finset.univ.map (⟨h,injPair m nmleaf h ht⟩ : {x : V // x∈B} ↪ V)
  have G3 : G.card=3 := by rw [Finset.card_map,Finset.card_univ,Fintype.card_coe,hB]
  have H3 : H.card=3 := by rw [Finset.card_map,Finset.card_univ,Fintype.card_coe,hB]
  have Gx (x : V) (hx : x∈G) : ∃ a : {x : V // x∈B}, x=g a := by obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx; exact ⟨a,rfl⟩
  have Hx (x : V) (hx : x∈H) : ∃ a : {x : V // x∈B}, x=h a := by obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx; exact ⟨a,rfl⟩
  have GH : Disjoint G H := by
    apply Finset.disjoint_left.mpr
    intro x ga ha
    obtain ⟨a,eg⟩ := Gx x ga
    obtain ⟨b,eh⟩ := Hx x ha
    have eq : tag R P x={q,f a.val} := eg.symm ▸ gt a
    have eq' : tag R P x={m,f b.val} := eh.symm ▸ ht b
    have ht : m∈tag R P x := by simp [eq']
    rw [eq,Finset.mem_insert,Finset.mem_singleton] at ht
    exact ht.elim nmq (nmleaf a.val (subB a.property))
  let U := G∪H
  have inZ (x : V) (hx : x∈U) : x∈Z := by
    rcases Finset.mem_union.mp hx with H|H
    · obtain ⟨a,rfl⟩ := Gx x H
      exact gz a
    · obtain ⟨a,rfl⟩ := Hx x H
      exact hz a
  have two (x : V) (hx : x∈U) : (tag R P x).card=2 := by
    rcases Finset.mem_union.mp hx with H|H
    · obtain ⟨a,rfl⟩ := Gx x H
      exact (congrArg Finset.card (gt a)).trans (Finset.card_pair (nqleaf a.val (subB a.property)))
    · obtain ⟨a,rfl⟩ := Hx x H
      exact (congrArg Finset.card (ht a)).trans (Finset.card_pair (nmleaf a.val (subB a.property)))
  have p_not : p∉U := fun H => Finset.disjoint_left.mp S.disj (inZ _ H) pE
  have s_not : s∉U := fun H => by
    have A := two s H
    change tag R P s={q} at ts
    rw [ts,Finset.card_singleton] at A
    omega
  have nps : p≠s := fun h => Finset.disjoint_left.mp S.disj sz (h ▸ pE)
  let F := insert p (insert s U)
  have F8 : F.card=8 := by
    unfold F U at *
    rw [Finset.card_insert_of_notMem (by simp [nps,p_not]),Finset.card_insert_of_notMem s_not,
      Finset.card_union_of_disjoint GH,G3,H3]
  have all_red (x : V) (hx : x∈F) : R r x := by
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact p_red
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact rs
    rcases Finset.mem_union.mp hx with HX|HX
    · obtain ⟨a,rfl⟩ := Gx x HX
      exact red_g a
    · obtain ⟨a,rfl⟩ := Hx x HX
      exact red_h a
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0<(W \ B).card by
    rw [Finset.card_sdiff_of_subset subB,hW,hB]; decide)
  obtain ⟨jw,jn⟩ := Finset.mem_sdiff.mp hj
  obtain ⟨jt,jz,tj⟩ := leaf j jw
  have j_np : j≠p := fun e => Finset.disjoint_left.mp S.disj jz (e.symm ▸ pE)
  have j_ns : j≠s := fun e => nqleaf j jw (Finset.singleton_inj.mp (ts.symm.trans (e ▸ tj)))
  have j_nU : j∉U := fun H => by have E := two j H; rw [tj,Finset.card_singleton] at E; omega
  have j_nF : j∉F := by simp [F,j_np,j_ns,j_nU]
  have black : ¬R r j := R39P5End.actual_degree_saturated R F j (h8 r) F8 all_red j_nF
  rcases Finset.mem_union.mp (full.symm ▸ jw) with jl|ja
  · obtain ⟨e,ez,et⟩ := (q2_leaf_support_data R u C.z v m j jl).2.2.2
    have er := actual_p5_force_endpoint_hit R S T hT r j y e p (f j) m rz jz yz ez jt hy black
      tr tj ty et (npleaf j jw) nmp (nmleaf j jw)
    have enp : e≠p := fun H => Finset.disjoint_left.mp S.disj ez (H.symm ▸ pE)
    have ens : e≠s := by
      intro H
      have c := congrArg Finset.card (et.symm.trans (H.symm ▸ ts))
      rw [Finset.card_pair (nmleaf j jw),Finset.card_singleton] at c
      omega
    have eN : e∉U := by
      intro He
      rcases Finset.mem_union.mp He with gE|hE
      · obtain ⟨a,hGa⟩ := Gx e gE
        have T : tag R P e={q,f a.val} := hGa.symm ▸ gt a
        have mT : m∈tag R P e := et.symm ▸ (by simp : m∈({m,f j}:Finset V))
        rw [T,Finset.mem_insert,Finset.mem_singleton] at mT
        exact mT.elim nmq (nmleaf a.val (subB a.property))
      · obtain ⟨a,hHa⟩ := Hx e hE
        have T : tag R P e={m,f a.val} := hHa.symm ▸ ht a
        have nf : f j≠f a.val := fun E => jn ((lf_inj j a.val jw (subB a.property) E).symm ▸ a.property)
        exact fixed_pair_ne m (f j) (f a.val) (nmleaf j jw).symm nf (et.symm.trans T)
    have enF : e∉F := by simp [F,enp,ens,eN]
    exact R39P5End.actual_degree_saturated R F e (h8 r) F8 all_red enF er
  · exact black (actual_q2Wing_red R u C.z v r p j S hR tr ja)

#print axioms actual_p5_q2_impossible
end R39DoubleLedger


