module
public import R39Q1WingCount
@[expose] public section


namespace R39DoubleLedger
open R39P56Tags R39P56Support R39P56Root R39P56Singleton
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_q1_full_support_aux_at_most_one (u z v r b p : V)
    (S : Setup R (left R u v) (resid R u z) z)
    (hT : ∀ x∈block R u z v, ∀ y∈block R u z v, ¬R x y)
    (hq : qSet R u z v={r}) (tr : tag R (left R u v) r={p})
    (hb : b∉targets R (left R u v) (resid R u z))
    (full : supportSet R (left R u v) (resid R u z) b=targets R (left R u v) (resid R u z)) :
    ((auxDoubles R (left R u v) (resid R u z)).image (tag R (left R u v))).card≤1 := by
  classical
  let P := left R u v
  let Z := resid R u z
  let T := block R u z v
  let L := targets R P Z
  let E := auxDoubles R P Z
  have hrQ : r∈qSet R u z v := by rw [hq]; simp
  have hr := (Finset.mem_filter.mp hrQ).1
  have kp : p∈P := (Finset.mem_filter.mp (show p∈tag R P r by rw [tr]; simp)).1
  have hp : p∈L := Finset.mem_filter.mpr ⟨kp,r,hr,tr⟩
  have support (a x : V) (hx : x∈Z) (ta : tag R P x={a}) : HasDouble R P Z b a := by
    have ha : a∈P := (Finset.mem_filter.mp (show a∈tag R P x by rw [ta]; simp)).1
    have hl : a∈L := Finset.mem_filter.mpr ⟨ha,x,hx,ta⟩
    change a∈targets R P Z at hl
    rw [←full] at hl
    exact (Finset.mem_filter.mp hl).2
  have hCard : E.card≤1 := by
    apply Finset.card_le_one.mpr
    intro d1 hd1 d2 hd2
    by_contra kn
    obtain ⟨s,p',q,_,hs,hrs,hqp,tP,ts,td1⟩ := q1_aux_real_wing R u z v r S hT hq ⟨d1,hd1⟩
    obtain ⟨t,p'',a,_,ht,hrt,hap,tP',tt,td2⟩ := q1_aux_real_wing R u z v r S hT hq ⟨d2,hd2⟩
    have ep : p'=p := Finset.singleton_inj.mp (tP.symm.trans tr)
    have ep' : p''=p := Finset.singleton_inj.mp (tP'.symm.trans tr)
    subst p'; subst p''
    change tag R P d1={p,q} at td1
    change tag R P d2={p,a} at td2
    have hqa : q≠a := by
      intro e
      subst a
      exact kn (actual_tag_inj_on_known R S (Finset.mem_filter.mp hd1).1 (Finset.mem_filter.mp hd2).1
        (td1.trans td2.symm))
    obtain ⟨yr,hyr,tyr⟩ := support p r hr tr
    obtain ⟨ys,hys,tys⟩ := support q s hs ts
    obtain ⟨yt,hyt,tyt⟩ := support a t ht tt
    have hdp := fun a (ha : a∈E) => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).1
    have bhp : b≠p := fun h => hb (h.symm ▸ hp)
    have bhq : b≠q := by
      intro H; subst q
      have H : b∈tag R P s := by rw [ts]; simp
      exact hb (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp H).1,s,hs,ts⟩)
    have bha : b≠a := by
      intro H; subst a
      have H : b∈tag R P t := by rw [tt]; simp
      exact hb (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp H).1,t,ht,tt⟩)
    have singleDouble (x y j l n : V) (tx : tag R P x={j})
        (ty : tag R P y={l,n}) (h : l≠n) : x≠y := by
      intro H
      subst y
      have H := congrArg Finset.card (tx.symm.trans ty)
      rw [Finset.card_singleton,Finset.card_pair h] at H
      omega
    have nrYr := singleDouble r yr p b p tr tyr bhp
    have nrYs := singleDouble r ys p b q tr tys bhq
    have nrYt := singleDouble r yt p b a tr tyt bha
    have nrD1 := singleDouble r d1 p p q tr td1 hqp.symm
    have nrD2 := singleDouble r d2 p p a tr td2 hap.symm
    have nsYs := singleDouble s ys q b q ts tys bhq
    have nsYt := singleDouble s yt q b a ts tyt bha
    have ntYs := singleDouble t ys a b q tt tys bhq
    have ntYt := singleDouble t yt a b a tt tyt bha
    have nst : s≠t := fun H => hqa (Finset.singleton_inj.mp (ts.symm.trans (H ▸ tt)))
    have ny (x y j k : V) (tx : tag R P x={b,j}) (ty : tag R P y={b,k}) (hn : j≠k) (hj : j≠b) : x≠y := by
      intro H
      subst y
      have hx : j∈tag R P x := by simp [tx]
      simpa [ty,hn,hj] using hx
    have nYRYS := ny yr ys p q tyr tys hqp.symm bhp.symm
    have nYRYT := ny yr yt p a tyr tyt hap.symm bhp.symm
    have nYSYT := ny ys yt q a tys tyt hqa bhq.symm
    have nD (x y j k c : V) (tx : tag R P x={b,c}) (ty : tag R P y={j,k})
        (h1 : b≠j) (h2 : b≠k) : x≠y := by
      intro H
      subst y
      have hx : b∈tag R P x := by simp [tx]
      simpa [ty,h1,h2] using hx
    have nYSD1 := nD ys d1 p q q tys td1 bhp bhq
    have nYRD1 := nD yr d1 p q p tyr td1 bhp bhq
    have nYTD2 := nD yt d2 p a a tyt td2 bhp bha
    have nYRD2 := nD yr d2 p a p tyr td2 bhp bha
    have h41 : ({r,ys,d1,yr}:Finset V).card=4 := by
      simp [Finset.card_insert_of_notMem,nrYs,nrD1,nrYr,nYSD1,nYRYS.symm,nYRD1.symm]
    have h42 : ({r,yt,d2,yr}:Finset V).card=4 := by
      simp [Finset.card_insert_of_notMem,nrYt,nrD2,nrYr,nYTD2,nYRYT.symm,nYRD2.symm]
    have h4 : ({s,t,ys,yt}:Finset V).card=4 := by
      simp [Finset.card_insert_of_notMem,nst,nsYs,nsYt,ntYs,ntYt,nYSYT]
    exact actual_support_at_most_one_neighbor R S r s t d1 d2 yr ys yt p q a b hr hs ht
      (hdp d1 hd1) (hdp d2 hd2) hyr hys hyt h41 h42 h4 hrs hrt tr ts tt td1 td2
      tyr tys tyt
  exact Finset.card_image_le.trans hCard

#print axioms actual_q1_full_support_aux_at_most_one
end R39DoubleLedger

