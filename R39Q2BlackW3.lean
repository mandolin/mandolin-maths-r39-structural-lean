module
public import R39Q2ReverseZero
@[expose] public section

open scoped BigOperators
namespace R39DoubleLedger
open R39RootBudget R39LayerThree R39RootActual R39CrossActual R39Skeleton
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

def q2Tau (a : V) (b : RootBlack R a) : ℕ :=
  ∑ q ∈ Finset.univ.filter (fun q : RootBlack R a => inside R a q b), actualLabel R a q

noncomputable instance q2Walk3Fintype (a b : V) : Fintype (W3Tail R a b) := by
  unfold W3Tail
  infer_instance

/-- At a black endpoint, a 3-walk's penultimate vertex is actually black
from the starting root; the middle edge lies in that root's cross graph. -/
def actual_black_w3_sigma (a : V) (b : RootBlack R a)
    (sym : ∀ x y, R x y ↔ R y x)
    (tri : ∀ x y z, R x y → R y z → ¬R z x) :
    W3Tail R a b.val ≃ (Σ q : {q : RootBlack R a // inside R a q b},
      {p : V // R a p ∧ R p q.val.val}) where
  toFun w := ⟨⟨⟨w.val.2,fun H => b.property.2 (by have K := w.property.2.2; rw [H] at K; exact (sym _ _).mp K),
      tri _ _ _ w.property.1 w.property.2.1⟩,w.property.2.2⟩,
      ⟨w.val.1,w.property.1,w.property.2.1⟩⟩
  invFun w := ⟨(w.2.val,w.1.val.val),w.2.property.1,w.2.property.2,w.1.property⟩
  left_inv := by rintro ⟨⟨x,y⟩,h⟩; rfl
  right_inv := by rintro ⟨⟨⟨q,_,_⟩,_⟩,⟨p,_,_⟩⟩; rfl

theorem actual_black_w3_tau (a : V) (b : RootBlack R a)
    (sym : ∀ x y, R x y ↔ R y x)
    (tri : ∀ x y z, R x y → R y z → ¬R z x) :
    Fintype.card (W3Tail R a b.val)=q2Tau R a b := by
  classical
  rw [Fintype.card_congr (actual_black_w3_sigma R a b sym tri),Fintype.card_sigma]
  unfold q2Tau
  let B := Finset.univ.filter (fun q : RootBlack R a => inside R a q b)
  have H (q : {q : RootBlack R a // inside R a q b}) :
      Fintype.card {p : V // R a p ∧ R p q.val.val}=actualLabel R a q.val := by
    rw [Fintype.card_subtype]
    change _ = ((rootRed R a).filter (fun x => R x q.val.val)).card
    simp [rootRed,Finset.filter_filter,and_comm]
  simp_rw [H]
  exact (Finset.sum_subtype B (fun x => by simp only [B,Finset.mem_filter,Finset.mem_univ,true_and]) (actualLabel R a)).symm

theorem actual_black_w3_affine (a : V) (b : RootBlack R a)
    (sym : ∀ x y, R x y ↔ R y x)
    (tri : ∀ x y z, R x y → R y z → ¬R z x)
    (reg : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card=8)
    (hRange : ∀ q : RootBlack R a, actualLabel R a q=1 ∨ actualLabel R a q=2 ∨ actualLabel R a q=3) :
    (Fintype.card (W3Tail R a b.val):ℤ)=14-(actualLabel R a b:ℤ)+eps (inside R a) (actualLabel R a) b := by
  classical
  let l := actualLabel R a
  let E := inside R a
  let N := Finset.univ.filter (fun q : RootBlack R a => E q b)
  let d (i : ℕ) := layerEdges E l i b
  have weights (x : RootBlack R a) :
      l x = (if l x=1 then 1 else 0)+(if l x=2 then 2 else 0)+(if l x=3 then 3 else 0) := by
    rcases hRange x with h|h|h <;> simp [l,h]
  have counts (x : RootBlack R a) :
      (1:ℕ) = (if l x=1 then 1 else 0)+(if l x=2 then 1 else 0)+(if l x=3 then 1 else 0) := by
    rcases hRange x with h|h|h <;> simp [l,h]
  have NN (i : ℕ) : (N.filter (fun x => l x=i)).card=d i := by
    unfold N d layerEdges
    simp [rootRed,Finset.filter_filter,and_comm]
  have w := Finset.sum_congr (rfl : N=N) (fun x _ => weights x)
  have n := Finset.sum_congr (rfl : N=N) (fun x _ => counts x)
  simp_rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,NN] at w n
  have dg := actual_degree_add_label R a sym reg b
  change N.card+l b=8 at dg
  have t := actual_black_w3_tau R a b sym tri
  change Fintype.card (W3Tail R a b.val)=(∑ x∈N,l x) at t
  change (∑ x∈N,l x)=d 1*1+d 2*2+d 3*3 at w
  change N.card*1=d 1*1+d 2*1+d 3*1 at n
  change (Fintype.card (W3Tail R a b.val):ℤ)=14-(l b:ℤ)+eps E l b
  unfold eps
  change _=14-(l b:ℤ)+(d 3+2-d 1-l b)
  omega

#print axioms actual_black_w3_tau
#print axioms actual_black_w3_affine
end R39DoubleLedger



