module
public import R39Q2SupportedStar
@[expose] public section

namespace R39DoubleLedger
open R39P56Tags R39P56Support R39P56Root R39P56Singleton R39SelectedRoot
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

noncomputable def q2LeafSupport (u z v m : V) : Finset V := by
  classical
  exact (q2Leaves R u z v).filter (fun x => HasDouble R (left R u v) (resid R u z)
    m (q2LeafTag R (left R u v) x))

theorem q2_leaf_support_data (u z v m x : V) (hx : x∈q2LeafSupport R u z v m) :
    let P := left R u v
    let Z := resid R u z
    let b := q2LeafTag R P x
    x∈block R u z v ∧ x∈Z ∧ tag R P x={b} ∧ HasDouble R P Z m b := by
  classical
  obtain ⟨hle,hD⟩ := Finset.mem_filter.mp hx
  obtain ⟨hxT,hcard⟩ := Finset.mem_filter.mp hle
  exact ⟨hxT,(Finset.mem_filter.mp hxT).1,q2LeafTag_eq R hcard,hD⟩

theorem actual_q2_center_support_bounds (u z v r s p q m : V)
    (S : Setup R (left R u v) (resid R u z) z)
    (hr : r∈qSet R u z v) (hs : s∈qSet R u z v) (tr : tag R (left R u v) r={p})
    (ts : tag R (left R u v) s={q}) (npq : p≠q)
    (hm : m∉targets R (left R u v) (resid R u z))
    (sp : HasDouble R (left R u v) (resid R u z) m p) :
    ((q2Wings R u z v p)∩(q2LeafSupport R u z v m)).card≤1 ∧
      (HasDouble R (left R u v) (resid R u z) p q →
       HasDouble R (left R u v) (resid R u z) m q →
       (q2Wings R u z v p)∩(q2LeafSupport R u z v m)=∅) := by
  classical
  let P := left R u v
  let Z := resid R u z
  have leaf (x : V) (hx : x∈q2Wings R u z v p∩q2LeafSupport R u z v m) :
      let b := q2LeafTag R P x
      x∈Z ∧ tag R P x={b} ∧ p≠b ∧ q≠b ∧
        HasDouble R P Z p b ∧ HasDouble R P Z m b := by
    have ⟨hxt,hxz,tx,dm⟩ := q2_leaf_support_data R u z v m x (Finset.mem_inter.mp hx).2
    refine ⟨hxz,tx,?_,?_,((mem_q2Wings R u z v p x).mp (Finset.mem_inter.mp hx).1).2,dm⟩
    · intro e
      have E := real_singleton_tag_injective R S r x p (Finset.mem_filter.mp hr).1 hxz tr (tx.trans (congrArg (fun b : V => ({b}:Finset V)) e.symm))
      exact (Finset.mem_filter.mp hr).2.1 (E.symm ▸ (Finset.mem_filter.mp hxt).2)
    · intro e
      have E := real_singleton_tag_injective R S s x q (Finset.mem_filter.mp hs).1 hxz ts (tx.trans (congrArg (fun b : V => ({b}:Finset V)) e.symm))
      exact (Finset.mem_filter.mp hs).2.1 (E.symm ▸ (Finset.mem_filter.mp hxt).2)
  constructor
  · refine Finset.card_le_one.mpr (fun x hx y hy => ?_)
    obtain ⟨hxz,tx,px,_,dx,mx⟩ := leaf x hx
    obtain ⟨hyz,ty,py,_,dy,my⟩ := leaf y hy
    by_contra hn
    have nxy : q2LeafTag R P x≠q2LeafTag R P y := by
      intro E
      exact hn (real_singleton_tag_injective R S x y _ hxz hyz tx (by simpa [←E] using ty))
    exact actual_supported_star_no R S r x y p _ _ m (Finset.mem_filter.mp hr).1 hxz hyz
      tr tx ty px py nxy hm dx dy sp mx my
  · intro hD sq
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxz,tx,px,qx,dx,mx⟩ := leaf x hx
    exact actual_supported_star_no R S r s x p q _ m (Finset.mem_filter.mp hr).1
      (Finset.mem_filter.mp hs).1 hxz tr ts tx npq px qx hm hD dx sp sq mx

theorem actual_q2_both_supported_disjoint (u z v r s p q m : V)
    (S : Setup R (left R u v) (resid R u z) z)
    (hr : r∈qSet R u z v) (hs : s∈qSet R u z v) (tr : tag R (left R u v) r={p})
    (ts : tag R (left R u v) s={q}) (npq : p≠q)
    (hm : m∉targets R (left R u v) (resid R u z))
    (sp : HasDouble R (left R u v) (resid R u z) m p)
    (sq : HasDouble R (left R u v) (resid R u z) m q) :
    Disjoint (q2LeafSupport R u z v m) (q2Wings R u z v p∩q2Wings R u z v q) := by
  apply Finset.disjoint_left.mpr
  intro x hx hW
  obtain ⟨hWr,hWs⟩ := Finset.mem_inter.mp hW
  obtain ⟨hxt,hxz,tx,mx⟩ := q2_leaf_support_data R u z v m x hx
  let P := left R u v
  let a := q2LeafTag R P x
  have ne (y b : V) (hy : y∈qSet R u z v) (ty : tag R P y={b}) : a≠b := by
    intro e
    have E := real_singleton_tag_injective R S y x b (Finset.mem_filter.mp hy).1 hxz ty (tx.trans (congrArg (fun b : V => ({b}:Finset V)) e))
    exact (Finset.mem_filter.mp hy).2.1 (E.symm ▸ (Finset.mem_filter.mp hxt).2)
  have swap (b : V) (H : HasDouble R P (resid R u z) b a) : HasDouble R P (resid R u z) a b := by
    obtain ⟨y,hy,ty⟩ := H
    exact ⟨y,hy,ty.trans (Finset.pair_comm _ _)⟩
  exact actual_supported_star_no R S x r s a p q m hxz (Finset.mem_filter.mp hr).1
    (Finset.mem_filter.mp hs).1 tx tr ts (ne r p hr tr) (ne s q hs ts) npq hm
    (swap p ((mem_q2Wings R u z v p x).mp hWr).2)
    (swap q ((mem_q2Wings R u z v q x).mp hWs).2) mx sp sq

#print axioms actual_q2_center_support_bounds
#print axioms actual_q2_both_supported_disjoint
end R39DoubleLedger

