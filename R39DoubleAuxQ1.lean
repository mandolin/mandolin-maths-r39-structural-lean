module
public import R39DoubleLedger
public import R39P6QOneTwo
public import R39P5Middle
@[expose] public section


namespace R39DoubleLedger
open R39P56Tags R39P56Support R39P56Root R39P56Singleton R39SelectedRoot
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_q1_aux_le_three (u z v r : V) (S : Setup R (left R u v) (resid R u z) z)
    (hT : ∀ x∈block R u z v, ∀ y∈block R u z v, ¬R x y)
    (huv : R u v) (hq : qSet R u z v={r})
    (hcap : ∀ a b, a≠b → ¬R a b →
      (Finset.univ.filter (fun x => R a x ∧ R b x)).card≤3) :
    ((auxDoubles R (left R u v) (resid R u z)).image (tag R (left R u v))).card≤3 := by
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
  choose x p hx hxZ hR hne hTag hDouble using witness
  let em : {d : V // d∈L} ↪ {a : V // a∈T.filter (R r)} :=
    ⟨fun d => ⟨x d,Finset.mem_filter.mpr ⟨hx d,hR d⟩⟩,by
      intro a b he
      have hxEq : x a=x b := congrArg Subtype.val he
      have hpEq : p a=p b := Finset.singleton_inj.mp ((hTag a).symm.trans (hxEq.symm ▸ hTag b))
      have hEq : tag R P a.val=tag R P b.val := by rw [hDouble a,hDouble b,hpEq]
      exact Subtype.ext (actual_tag_inj_on_known R S (Finset.mem_filter.mp a.property).1 (Finset.mem_filter.mp b.property).1 hEq)⟩
  have hc := Fintype.card_le_of_embedding em
  rw [Fintype.card_coe,Fintype.card_coe] at hc
  exact Finset.card_image_le.trans (hc.trans (R39P5Middle.actual_U_T_hits_le_three R u z v r huv hrZ hrn hcap))

#print axioms actual_q1_aux_le_three
end R39DoubleLedger
