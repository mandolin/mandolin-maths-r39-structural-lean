module
public import R39Q2SupportedWings
@[expose] public section

namespace R39DoubleLedger
open scoped Classical
open R39P56Tags R39P56Support R39P56Root R39P56Singleton
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_q2_aux_count_bound (u z v r s p q : V)
    (S : Setup R (left R u v) (resid R u z) z)
    (hT : ∀ x∈block R u z v, ∀ y∈block R u z v, ¬R x y)
    (hq : qSet R u z v={r,s})
    (tr : tag R (left R u v) r={p}) (ts : tag R (left R u v) s={q}) :
    let P := left R u v
    let Z := resid R u z
    ((auxDoubles R P Z).image (tag R P)).card ≤
      (q2Wings R u z v p).card+(q2Wings R u z v q).card+
      if HasDouble R P Z p q then 1 else 0 := by
  classical
  dsimp only
  let P := left R u v
  let Z := resid R u z
  let Ap := (q2Wings R u z v p).image (fun x => ({p,q2LeafTag R P x}:Finset V))
  let Bq := (q2Wings R u z v q).image (fun x => ({q,q2LeafTag R P x}:Finset V))
  let E : Finset (Finset V) := if HasDouble R P Z p q then {{p,q}} else ∅
  have memAp (x k : V) (hx : x∈q2Leaves R u z v) (tx : tag R P x={k})
      (hD : HasDouble R P Z p k) : ({p,k}:Finset V)∈Ap := by
    have t := q2LeafTag_eq R (Finset.mem_filter.mp hx).2
    have i := Finset.singleton_inj.mp (tx.symm.trans t)
    subst k
    exact Finset.mem_image.mpr ⟨x,(mem_q2Wings R u z v p x).mpr ⟨hx,hD⟩,rfl⟩
  have memBq (x k : V) (hx : x∈q2Leaves R u z v) (tx : tag R P x={k})
      (hD : HasDouble R P Z q k) : ({q,k}:Finset V)∈Bq := by
    have t := q2LeafTag_eq R (Finset.mem_filter.mp hx).2
    have i := Finset.singleton_inj.mp (tx.symm.trans t)
    subst k
    exact Finset.mem_image.mpr ⟨x,(mem_q2Wings R u z v q x).mpr ⟨hx,hD⟩,rfl⟩
  have sub : (auxDoubles R P Z).image (tag R P) ⊆ (Ap∪Bq)∪E := by
    intro xs hxs
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hxs
    obtain ⟨known,hsub⟩ := Finset.mem_filter.mp hd
    obtain ⟨hdz,hdc⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp known).1
    obtain ⟨j,k,hjk,td⟩ := Finset.card_eq_two.mp hdc
    have hj : j∈targets R P Z := hsub (by simp [td])
    have hk : k∈targets R P Z := hsub (by simp [td])
    obtain ⟨_,x,hxz,tx⟩ := Finset.mem_filter.mp hj
    obtain ⟨_,y,hyz,ty⟩ := Finset.mem_filter.mp hk
    have H := actual_q2_aux_location R u z v r s x y j k S hT hq hxz hyz hjk tx ty ⟨d,hdz,td⟩
    change tag R P r={p} at tr
    change tag R P s={q} at ts
    rw [td]
    rcases H with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨h,hy⟩|⟨h,hx⟩
    · have J := Finset.singleton_inj.mp (tx.symm.trans tr)
      have K := Finset.singleton_inj.mp (ty.symm.trans ts)
      subst j; subst k
      exact Finset.mem_union.mpr (Or.inr (by simp [E,show HasDouble R P Z p q from ⟨d,hdz,td⟩]))
    · have J := Finset.singleton_inj.mp (ty.symm.trans tr)
      have K := Finset.singleton_inj.mp (tx.symm.trans ts)
      subst j; subst k
      have tdp : tag R P d={p,q} := td.trans (Finset.pair_comm _ _)
      rw [Finset.pair_comm]
      exact Finset.mem_union.mpr (Or.inr (by simp [E,show HasDouble R P Z p q from ⟨d,hdz,tdp⟩]))
    · rcases h with rfl|rfl
      · have J := Finset.singleton_inj.mp (tx.symm.trans tr)
        subst j
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (memAp y k hy ty ⟨d,hdz,td⟩))))
      · have J := Finset.singleton_inj.mp (tx.symm.trans ts)
        subst j
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (memBq y k hy ty ⟨d,hdz,td⟩))))
    · rcases h with rfl|rfl
      · have K := Finset.singleton_inj.mp (ty.symm.trans tr)
        subst k
        rw [Finset.pair_comm]
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
          (memAp x j hx tx ⟨d,hdz,td.trans (Finset.pair_comm _ _)⟩))))
      · have K := Finset.singleton_inj.mp (ty.symm.trans ts)
        subst k
        rw [Finset.pair_comm]
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
          (memBq x j hx tx ⟨d,hdz,td.trans (Finset.pair_comm _ _)⟩))))
  have ha : Ap.card≤(q2Wings R u z v p).card := Finset.card_image_le
  have hb : Bq.card≤(q2Wings R u z v q).card := Finset.card_image_le
  have h₁ := Finset.card_union_le Ap Bq
  have h₂ := Finset.card_union_le (Ap∪Bq) E
  have h₃ := Finset.card_le_card sub
  have h₄ : E.card=if HasDouble R P Z p q then 1 else 0 := by by_cases h : HasDouble R P Z p q <;> simp [E,h]
  change ((auxDoubles R P Z).image (tag R P)).card≤_+_+if HasDouble R P Z p q then 1 else 0
  omega

#print axioms actual_q2_aux_count_bound
end R39DoubleLedger


