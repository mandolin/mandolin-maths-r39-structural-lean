module
public import R39Q2NoK23
@[expose] public section

namespace R39DoubleLedger
open R39P56Tags R39P56Support
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

/-- For three distinct realized labels supported at one missing target,
two auxiliary edges incident to the same label are impossible. -/
theorem actual_supported_star_no {P Z : Finset V} {beta : V} (S : Setup R P Z beta)
    (r s t pr ps pt a : V)
    (hr : r∈Z) (hs : s∈Z) (ht : t∈Z)
    (tr : tag R P r={pr}) (ts : tag R P s={ps}) (tt : tag R P t={pt})
    (nrs : pr≠ps) (nrt : pr≠pt) (nst : ps≠pt)
    (hA : a∉targets R P Z)
    (hrs : HasDouble R P Z pr ps) (hrt : HasDouble R P Z pr pt)
    (sr : HasDouble R P Z a pr) (ss : HasDouble R P Z a ps)
    (st : HasDouble R P Z a pt) : False := by
  have ne (x b : V) (hx : x∈Z) (tx : tag R P x={b}) : a≠b := by
    intro e
    subst b
    have ha : a∈tag R P x := by simp [tx]
    exact hA (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1,x,hx,tx⟩)
  have nar := ne r pr hr tr
  have nas := ne s ps hs ts
  have nat := ne t pt ht tt
  obtain ⟨ds,hds,tds⟩ := hrs
  obtain ⟨dt,hdt,tdt⟩ := hrt
  obtain ⟨yr,hyr,tyr⟩ := sr
  obtain ⟨ys,hys,tys⟩ := ss
  obtain ⟨yt,hyt,tyt⟩ := st
  have rd : R r s := actual_H_edge_red R S r s pr ps hr hs nrs tr ts ⟨ds,hds,tds⟩
  have rt : R r t := actual_H_edge_red R S r t pr pt hr ht nrt tr tt ⟨dt,hdt,tdt⟩
  have pairDiff (b c d : V) (h1 : a≠c) (h2 : a≠d) :
      ({a,b}:Finset V)≠{c,d} := by
    intro e
    have ha : a∈({c,d}:Finset V) := by rw [←e]; simp
    simpa [h1,h2] using ha
  refine actual_support_at_most_one_neighbor R S r s t ds dt yr ys yt pr ps pt a
    hr hs ht hds hdt hyr hys hyt ?_ ?_ ?_ rd rt tr ts tt tds tdt tyr tys tyt
  · apply card_four_of_tag_distinct R P <;> simp only [tr,tys,tds,tyr]
    · exact singleton_ne_pair _ _ _ nas
    · exact singleton_ne_pair _ _ _ nrs
    · exact singleton_ne_pair _ _ _ nar
    · exact pairDiff _ _ _ nar nas
    · exact fixed_pair_ne _ _ _ nas.symm nrs.symm
    · exact (pairDiff _ _ _ nar nas).symm
  · apply card_four_of_tag_distinct R P <;> simp only [tr,tyt,tdt,tyr]
    · exact singleton_ne_pair _ _ _ nat
    · exact singleton_ne_pair _ _ _ nrt
    · exact singleton_ne_pair _ _ _ nar
    · exact pairDiff _ _ _ nar nat
    · exact fixed_pair_ne _ _ _ nat.symm nrt.symm
    · exact (pairDiff _ _ _ nar nat).symm
  · apply card_four_of_tag_distinct R P <;> simp only [ts,tt,tys,tyt]
    · simp [nst]
    · exact singleton_ne_pair _ _ _ nas
    · exact singleton_ne_pair _ _ _ nat
    · exact singleton_ne_pair _ _ _ nas
    · exact singleton_ne_pair _ _ _ nat
    · exact fixed_pair_ne _ _ _ nas.symm nst

#print axioms actual_supported_star_no
end R39DoubleLedger
