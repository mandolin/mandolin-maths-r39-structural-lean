module
public import R39Q2RowCompanions
@[expose] public section

namespace R39DoubleLedger
open R39P56Tags R39P56Support R39P56Root R39P56Singleton R39SelectedRoot
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_q2_full_support_five (u z v r p m : V)
    (S : Setup R (left R u v) (resid R u z) z)
    (hr : r∈qSet R u z v) (tr : tag R (left R u v) r={p})
    (h4 : (q2Leaves R u z v).card=4)
    (hAll : q2LeafSupport R u z v m=q2Leaves R u z v)
    (hp : HasDouble R (left R u v) (resid R u z) m p) :
    5≤(supportSet R (left R u v) (resid R u z) m).card := by
  classical
  let P := left R u v
  let Z := resid R u z
  let W := q2Leaves R u z v
  let f := q2LeafTag R P
  have data (x : V) (hx : x∈W) :
      x∈block R u z v ∧ x∈Z ∧ tag R P x={f x} ∧ HasDouble R P Z m (f x) :=
    q2_leaf_support_data R u z v m x (hAll.symm ▸ hx)
  have inj : ∀ a∈W, ∀ b∈W, f a=f b → a=b := by
    intro a ha b hb e
    obtain ⟨_,haz,ta,_⟩ := data a ha
    obtain ⟨_,hbz,tb,_⟩ := data b hb
    exact real_singleton_tag_injective R S a b (f a) haz hbz ta (tb.trans (congrArg (fun v : V => ({v}:Finset V)) e.symm))
  let A := W.image f
  have not_in : p∉A := by
    intro H
    obtain ⟨x,hx,hxp⟩ := Finset.mem_image.mp H
    obtain ⟨xt,xz,tx,_⟩ := data x hx
    have E := real_singleton_tag_injective R S r x p (Finset.mem_filter.mp hr).1 xz tr
      (tx.trans (congrArg (fun v : V => ({v}:Finset V)) hxp))
    exact (Finset.mem_filter.mp hr).2.1 (E.symm ▸ (Finset.mem_filter.mp xt).2)
  have cA : A.card=4 := (Finset.card_image_iff.mpr inj).trans h4
  have sub : insert p A⊆supportSet R P Z m := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h|h
    · subst x
      have H : p∈tag R P r := tr.symm ▸ Finset.mem_singleton_self _
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp H).1,r,
        (Finset.mem_filter.mp hr).1,tr⟩,hp⟩
    · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨_,wz,tw,hD⟩ := data w hw
      have H : f w∈tag R P w := tw.symm ▸ Finset.mem_singleton_self _
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp H).1,w,wz,tw⟩,hD⟩
  have H := Finset.card_le_card sub
  rwa [Finset.card_insert_of_notMem not_in,cA] at H

theorem actual_q2_t_row_six_and_omit {P Z : Finset V} {beta : V} (S : Setup R P Z beta)
    (m x : V) (hm : m∉targets R P Z)
    (h5 : 5≤(supportSet R P Z m).card)
    (hx : x∈Z) (tx : (tag R P x).card=3) (tm : m∈tag R P x)
    (cap : (Z.filter (R m)).card≤6) :
    (Z.filter (R m)).card=6 ∧
      ∀ y∈Z, (tag R P y).card=3 → y≠x → m∉tag R P y := by
  classical
  let J := supportSet R P Z m
  have hJ : ∀ j∈J, j≠m ∧ HasDouble R P Z m j := by
    intro j hj
    exact ⟨(fun E => hm (E ▸ (Finset.mem_filter.mp hj).1)),(Finset.mem_filter.mp hj).2⟩
  have H := actual_row_lower_by_companions R S m J {x} hJ (by
    intro y hy; obtain rfl := Finset.mem_singleton.mp hy
    exact ⟨hx,tm,by omega⟩)
  rw [Finset.card_singleton] at H
  change 5≤J.card at h5
  refine ⟨by omega,?_⟩
  intro y hy ty hyx hm'
  have H := actual_row_lower_by_companions R S m J {x,y} hJ (by
    intro w hw; rcases Finset.mem_insert.mp hw with rfl|h
    · exact ⟨hx,tm,by omega⟩
    · obtain rfl := Finset.mem_singleton.mp h
      exact ⟨hy,hm',by omega⟩)
  rw [Finset.card_pair hyx.symm] at H
  omega

#print axioms actual_q2_full_support_five
#print axioms actual_q2_t_row_six_and_omit
end R39DoubleLedger
