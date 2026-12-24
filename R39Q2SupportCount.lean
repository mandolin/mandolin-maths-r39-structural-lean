module
public import R39Q2SupportedWings
@[expose] public section

namespace R39DoubleLedger
open scoped Classical
open R39P56Tags R39P56Support R39P56Root R39P56Singleton
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_q2_support_count_bound (u z v r s p q m : V)
    (hq : qSet R u z v={r,s})
    (tr : tag R (left R u v) r={p}) (ts : tag R (left R u v) s={q}) :
    let P := left R u v
    let Z := resid R u z
    (supportSet R P Z m).card ≤ (q2LeafSupport R u z v m).card +
      (if HasDouble R P Z m p then 1 else 0) + (if HasDouble R P Z m q then 1 else 0) := by
  dsimp only
  let P := left R u v
  let Z := resid R u z
  let L := (q2LeafSupport R u z v m).image (q2LeafTag R P)
  let E : Finset V := if HasDouble R P Z m p then {p} else ∅
  let F : Finset V := if HasDouble R P Z m q then {q} else ∅
  have sub : supportSet R P Z m ⊆ (L∪E)∪F := by
    intro x hx
    obtain ⟨xT,hxD⟩ := Finset.mem_filter.mp hx
    obtain ⟨_,t,ht,tt⟩ := Finset.mem_filter.mp xT
    have tag1 : (tag R P t).card=1 := by simp [tt]
    by_cases h : R v t
    · have hl : t∈q2Leaves R u z v := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ht,h⟩,tag1⟩
      have tl := Finset.singleton_inj.mp ((q2LeafTag_eq R tag1).symm.trans tt)
      have hs : t∈q2LeafSupport R u z v m := Finset.mem_filter.mpr ⟨hl,by change HasDouble R P Z m (q2LeafTag R P t); rwa [tl]⟩
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨t,hs,tl⟩))))
    · have hU : t∈qSet R u z v := Finset.mem_filter.mpr ⟨ht,h,tag1⟩
      rw [hq,Finset.mem_insert,Finset.mem_singleton] at hU
      rcases hU with rfl|rfl
      · have xp := Finset.singleton_inj.mp (tt.symm.trans tr)
        subst x
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (by simp [E,hxD]))))
      · have xq := Finset.singleton_inj.mp (tt.symm.trans ts)
        subst x
        exact Finset.mem_union.mpr (Or.inr (by simp [F,hxD]))
  have hL : L.card≤(q2LeafSupport R u z v m).card := Finset.card_image_le
  have hE : E.card=if HasDouble R P Z m p then 1 else 0 := by by_cases h : HasDouble R P Z m p <;> simp [E,h]
  have hF : F.card=if HasDouble R P Z m q then 1 else 0 := by by_cases h : HasDouble R P Z m q <;> simp [F,h]
  have h1 := Finset.card_union_le L E
  have h2 := Finset.card_union_le (L∪E) F
  have h3 := Finset.card_le_card sub
  change (supportSet R P Z m).card ≤ _+(if HasDouble R P Z m p then 1 else 0)+(if HasDouble R P Z m q then 1 else 0)
  omega

#print axioms actual_q2_support_count_bound
end R39DoubleLedger

