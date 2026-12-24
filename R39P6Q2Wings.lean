module
public import R39P6Q2Roster
@[expose] public section


namespace R39DoubleLedger
open R39P56Tags R39P56Support R39P56Root R39P56Singleton R39SelectedRoot
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

noncomputable def q2LeafTag (P : Finset V) (x : V) : V :=
  if h : (tag R P x).card=1 then Classical.choose (Finset.card_eq_one.mp h) else x

theorem q2LeafTag_eq {P : Finset V} {x : V} (h : (tag R P x).card=1) :
    tag R P x={q2LeafTag R P x} := by
  unfold q2LeafTag
  rw [dif_pos h]
  exact Classical.choose_spec (Finset.card_eq_one.mp h)

noncomputable def q2Wings (u z v p : V) : Finset V := by
  classical
  exact (q2Leaves R u z v).filter (fun x =>
    HasDouble R (left R u v) (resid R u z) p (q2LeafTag R (left R u v) x))

theorem mem_q2Wings (u z v p x : V) : x∈q2Wings R u z v p ↔
    x∈q2Leaves R u z v ∧ HasDouble R (left R u v) (resid R u z) p
      (q2LeafTag R (left R u v) x) := by
  classical
  exact Finset.mem_filter

theorem actual_q2Wing_red (u z v r p x : V)
    (S : Setup R (left R u v) (resid R u z) z)
    (hr : r∈qSet R u z v) (tr : tag R (left R u v) r={p})
    (hx : x∈q2Wings R u z v p) : R r x := by
  obtain ⟨hl,hd⟩ := (mem_q2Wings R u z v p x).mp hx
  obtain ⟨hxt,hx1⟩ := Finset.mem_filter.mp hl
  obtain ⟨hxz,hxv⟩ := Finset.mem_filter.mp hxt
  obtain ⟨hrz,hrv,_⟩ := Finset.mem_filter.mp hr
  have hxTag := q2LeafTag_eq R hx1
  have hp : p≠q2LeafTag R (left R u v) x := by
    intro H
    exact hrv (by
      have rr : r=x := real_singleton_tag_injective R S r x p hrz hxz tr (by simpa [←H] using hxTag)
      exact rr.symm ▸ hxv)
  exact actual_H_edge_red R S r x p _ hrz hxz hp tr hxTag hd

theorem actual_q2Wing_card_le_three (u z v r p : V)
    (S : Setup R (left R u v) (resid R u z) z)
    (hr : r∈qSet R u z v) (tr : tag R (left R u v) r={p}) (huv : R u v)
    (hcap : ∀ a b, a≠b → ¬R a b →
      (Finset.univ.filter (fun x => R a x ∧ R b x)).card≤3) :
    (q2Wings R u z v p).card≤3 := by
  obtain ⟨hrz,hrv,_⟩ := Finset.mem_filter.mp hr
  have rnt : r∉block R u z v := fun H => hrv (Finset.mem_filter.mp H).2
  have sub : q2Wings R u z v p ⊆ (block R u z v).filter (R r) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ((mem_q2Wings R u z v p x).mp hx).1).1,
      actual_q2Wing_red R u z v r p x S hr tr hx⟩
  exact (Finset.card_le_card sub).trans (R39P5Middle.actual_U_T_hits_le_three R u z v r huv hrz rnt hcap)

theorem actual_q2Wings_disjoint_of_center_edge (u z v r s p q : V)
    (S : Setup R (left R u v) (resid R u z) z)
    (hr : r∈qSet R u z v) (hs : s∈qSet R u z v)
    (tr : tag R (left R u v) r={p}) (ts : tag R (left R u v) s={q})
    (hpq : p≠q) (hedge : HasDouble R (left R u v) (resid R u z) p q) :
    Disjoint (q2Wings R u z v p) (q2Wings R u z v q) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have a := actual_q2Wing_red R u z v r p x S hr tr hx
  have b := actual_q2Wing_red R u z v s q x S hs ts hy
  have c := actual_H_edge_red R S r s p q (Finset.mem_filter.mp hr).1
    (Finset.mem_filter.mp hs).1 hpq tr ts hedge
  exact S.tri r s x c b ((S.sym _ _).mp a)

#print axioms actual_q2Wing_card_le_three
#print axioms actual_q2Wings_disjoint_of_center_edge
end R39DoubleLedger

