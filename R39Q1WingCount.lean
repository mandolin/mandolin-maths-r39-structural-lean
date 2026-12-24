module
public import R39Q1SupportAvoid
@[expose] public section


namespace R39DoubleLedger
open R39P56Tags R39P56Support R39P56Root R39P56Singleton R39SelectedRoot
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem q1_aux_real_wing (u z v r : V) (S : Setup R (left R u v) (resid R u z) z)
    (hT : ∀ x∈block R u z v, ∀ y∈block R u z v, ¬R x y)
    (hq : qSet R u z v={r})
    (d : {d : V // d∈auxDoubles R (left R u v) (resid R u z)}) :
    ∃ x p c : V, x∈block R u z v ∧ x∈resid R u z ∧ R r x ∧ c≠p ∧
      tag R (left R u v) r={p} ∧ tag R (left R u v) x={c} ∧ tag R (left R u v) d.val={p,c} := by
  classical
  let P := left R u v
  let Z := resid R u z
  let T := block R u z v
  let L := auxDoubles R P Z
  have hrq : r∈qSet R u z v := by simp [hq]
  obtain ⟨hrZ,hrv,hrtag⟩ := Finset.mem_filter.mp hrq
  have hrn : r∉T := fun H => hrv (Finset.mem_filter.mp H).2
  have rst (x : V) (hx : x∈Z) (hs : (tag R P x).card=1) : x=r ∨ x∈T := by
    by_cases hb : R v x
    · exact Or.inr (Finset.mem_filter.mpr ⟨hx,hb⟩)
    · exact Or.inl (Finset.mem_singleton.mp (hq ▸ (Finset.mem_filter.mpr ⟨hx,hb,hs⟩ : x∈qSet R u z v)))
  obtain ⟨targetR,tr⟩ := Finset.card_eq_one.mp hrtag
  have witness (d : {d : V // d∈L}) :
      ∃ x : V, ∃ p : V, x∈T ∧ x∈Z ∧ R r x ∧ p≠targetR ∧ tag R P x={p} ∧ tag R P d.val={targetR,p} := by
    obtain ⟨known,sub⟩ := Finset.mem_filter.mp d.property
    have hD := (Finset.mem_filter.mp known).1
    obtain ⟨hdZ,hd2⟩ := Finset.mem_filter.mp hD
    obtain ⟨p,q,hpq,td⟩ := Finset.card_eq_two.mp hd2
    have hp : p∈targets R P Z := sub (by simp [td])
    have hq' : q∈targets R P Z := sub (by simp [td])
    obtain ⟨_,x,hx,tx⟩ := Finset.mem_filter.mp hp
    obtain ⟨_,y,hy,ty⟩ := Finset.mem_filter.mp hq'
    have xy : R x y := actual_H_edge_red R S x y p q hx hy hpq tx ty ⟨d.val,hdZ,td⟩
    have xx := rst x hx (by simp [tx])
    have yy := rst y hy (by simp [ty])
    rcases xx with hxR|hxT <;> rcases yy with hyR|hyT
    · subst x; subst y
      exact (S.irr _ xy).elim
    · subst x
      have hEq : p=targetR := Finset.singleton_inj.mp (tx.symm.trans tr)
      subst p
      exact ⟨y,q,hyT,hy,xy,hpq.symm,ty,td⟩
    · subst y
      have hEq : q=targetR := Finset.singleton_inj.mp (ty.symm.trans tr)
      subst q
      exact ⟨x,p,hxT,hx,(S.sym _ _).mp xy,hpq,tx,td.trans (Finset.pair_comm _ _)⟩
    · exact (hT _ hxT _ hyT xy).elim

  obtain ⟨x,c,hx,hz,hR,hne,tx,td⟩ := witness d
  exact ⟨x,targetR,c,hx,hz,hR,hne,tr,tx,td⟩

theorem actual_support_plus_aux_le_targets (u z v r a p d : V)
    (S : Setup R (left R u v) (resid R u z) z)
    (hT : ∀ x∈block R u z v, ∀ y∈block R u z v, ¬R x y)
    (hq : qSet R u z v={r}) (tr : tag R (left R u v) r={p})
    (hd : d∈block R u z v) (td : tag R (left R u v) d={a,p})
    (ha : a∉targets R (left R u v) (resid R u z)) :
    (supportSet R (left R u v) (resid R u z) a).card +
    ((auxDoubles R (left R u v) (resid R u z)).image (tag R (left R u v))).card ≤
    (targets R (left R u v) (resid R u z)).card := by
  classical
  let P := left R u v
  let Z := resid R u z
  let T := block R u z v
  let L := targets R P Z
  let E := auxDoubles R P Z
  let A := supportSet R P Z a
  have hA : A⊆L := Finset.filter_subset _ _
  have hrq : r∈qSet R u z v := by rw [hq]; simp
  have hrZ : r∈Z := (Finset.mem_filter.mp hrq).1
  have hpL : p∈L := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (show p∈tag R P r by rw [tr]; simp)).1,r,hrZ,tr⟩
  have hpA : a≠p := fun H => ha (H.symm ▸ hpL)
  have data (e : {e : V // e∈E}) : ∃ c∈L \ A, tag R P e.val={p,c} := by
    obtain ⟨x,j,c,hx,hxZ,_,hneq,tj,tx,te⟩ := q1_aux_real_wing R u z v r S hT hq e
    have hj : j=p := Finset.singleton_inj.mp (tj.symm.trans tr)
    subst j
    have hcP : c∈P := (Finset.mem_filter.mp (show c∈tag R P x by rw [tx]; simp)).1
    have hcL : c∈L := Finset.mem_filter.mpr ⟨hcP,x,hxZ,tx⟩
    have hnAC : a≠c := fun H => ha (H.symm ▸ hcL)
    have H : HasDouble R P Z p c := ⟨e.val,(Finset.mem_filter.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mp e.property).1).1).1,te⟩
    have hn := known_two_double_support_excluded R S T hT r x d p c a hrZ hxZ
      (Finset.mem_filter.mp hd).1 hx hd hneq.symm hpA hnAC tr tx td H
    exact ⟨c,Finset.mem_sdiff.mpr ⟨hcL,fun ha => hn (Finset.mem_filter.mp ha).2⟩,te⟩
  choose f hf ht using data
  let em : {e : V // e∈E} ↪ {c : V // c∈L \ A} := ⟨fun e => ⟨f e,hf e⟩,by
    intro x y h
    have H : f x=f y := congrArg Subtype.val h
    have hEq : tag R P x.val=tag R P y.val := by rw [ht x,ht y,H]
    exact Subtype.ext (actual_tag_inj_on_known R S (Finset.mem_filter.mp x.property).1
      (Finset.mem_filter.mp y.property).1 hEq)⟩
  have h1 := Fintype.card_le_of_embedding em
  rw [Fintype.card_coe,Fintype.card_coe,Finset.card_sdiff_of_subset hA] at h1
  have h2 : (E.image (tag R P)).card≤E.card := Finset.card_image_le
  have h3 := Finset.card_le_card hA
  change A.card + (E.image (tag R P)).card≤L.card
  omega

#print axioms q1_aux_real_wing
#print axioms actual_support_plus_aux_le_targets
end R39DoubleLedger
