module
public import R39P6Q1MissingT
@[expose] public section


namespace R39DoubleLedger
open R39P56Tags R39P56Support
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem known_two_double_support_excluded {P Z : Finset V} {beta : V}
    (S : Setup R P Z beta) (T : Finset V)
    (hT : ∀ x∈T, ∀ y∈T, ¬R x y)
    (r x d p q a : V)
    (hr : r∈Z) (hx : x∈Z) (hd : d∈Z) (hxT : x∈T) (hdT : d∈T)
    (hpq : p≠q) (hap : a≠p) (haq : a≠q)
    (tr : tag R P r={p}) (tx : tag R P x={q}) (td : tag R P d={a,p})
    (hH : HasDouble R P Z p q) :
    ¬HasDouble R P Z a q := by
  rintro ⟨e,he,te⟩
  obtain ⟨D,hD,tD⟩ := hH
  have txd : x≠d := by
    intro hh
    subst x
    have E := congrArg Finset.card (tx.symm.trans td)
    rw [Finset.card_singleton,Finset.card_pair hap] at E
    omega
  have txe : x≠e := by
    intro hh
    subst x
    have E := congrArg Finset.card (tx.symm.trans te)
    rw [Finset.card_singleton,Finset.card_pair haq] at E
    omega
  have txD : x≠D := by
    intro hh
    subst x
    have E := congrArg Finset.card (tx.symm.trans tD)
    rw [Finset.card_singleton,Finset.card_pair hpq] at E
    omega
  have hdD : d≠D := by
    intro H
    subst D
    have E : a∈tag R P d := by simp [td]
    simpa [tD,hap,haq] using E
  have heD : e≠D := by
    intro H
    subst D
    have E : a∈tag R P e := by simp [te]
    simpa [tD,hap,haq] using E
  have hde : d≠e := by
    intro H
    subst e
    have E : p∈tag R P d := by simp [td]
    simpa [te,hap.symm,hpq] using E
  have h4 : ({x,d,D,e}:Finset V).card=4 := by
    simp [Finset.card_insert_of_notMem,txd,txD,txe,hdD,hde,heD.symm]
  exact hT x hxT d hdT (actual_copy_support R S x D e d q p a hx hD he hd h4 tx
    (tD.trans (Finset.pair_comm _ _)) te td)

theorem extra_hit_one_of_two {P Z : Finset V} {beta : V}
    (S : Setup R P Z beta) (T : Finset V) (hT : ∀ x∈T, ∀ y∈T, ¬R x y)
    (r x d e p q a : V)
    (hr : r∈Z) (hx : x∈Z) (hd : d∈Z) (he : e∈Z)
    (hxT : x∈T) (hdT : d∈T) (heT : e∈T) (hrT : r∉T)
    (hpq : p≠q) (hap : a≠p) (haq : a≠q)
    (tr : tag R P r={p}) (tx : tag R P x={q})
    (td : tag R P d={a,p}) (te : tag R P e={a,q}) :
    ¬HasDouble R P Z p q ∧ (R r x ∨ R r e) := by
  refine ⟨fun h => known_two_double_support_excluded R S T hT r x d p q a
    hr hx hd hxT hdT hpq hap haq tr tx td h ⟨e,he,te⟩,?_⟩
  by_cases hrx : R r x
  · exact Or.inl hrx
  · apply Or.inr
    have nXd : x≠d := by
      intro H; subst d
      have hh := congrArg Finset.card (tx.symm.trans td)
      rw [Finset.card_singleton,Finset.card_pair hap] at hh
      omega
    have nXe : x≠e := by
      intro H; subst e
      have hh := congrArg Finset.card (tx.symm.trans te)
      rw [Finset.card_singleton,Finset.card_pair haq] at hh
      omega
    have nDe : d≠e := by
      intro H; subst e
      have hh : p∈tag R P d := by simp [td]
      simpa [te,hap.symm,hpq] using hh
    have nR (t : V) (ht : t∈T) : r≠t := fun H => hrT (H.symm ▸ ht)
    have h4 : ({r,e,x,d}:Finset V).card=4 := by
      simp [Finset.card_insert_of_notMem,nR _ heT,nR _ hxT,nR _ hdT,nXe.symm,nDe.symm,nXd]
    refine actual_four_forced_by_five_black R S r e x d {a,p,q} h4 ?_
      (card_three_le a p q) hrx
      (shared_tag_black R P r d p S.sym S.tri (by simp [tr]) (by simp [td]))
      (hT e heT x hxT) (hT e heT d hdT) (hT x hxT d hdT)
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with hh|hh|hh|hh <;> subst y
    · exact ⟨hr,by simp [tr]⟩
    · exact ⟨he,by simp [te]⟩
    · exact ⟨hx,by simp [tx]⟩
    · exact ⟨hd,by simp [td]⟩

#print axioms known_two_double_support_excluded
#print axioms extra_hit_one_of_two
end R39DoubleLedger
