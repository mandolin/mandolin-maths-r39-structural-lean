module
public import R39Q2RedW3
@[expose] public section

open scoped BigOperators
namespace R39DoubleLedger
open R39RootBudget R39LayerThree R39RootActual R39CrossActual R39Skeleton
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

def q2W3Reverse (sym : ∀ a b, R a b ↔ R b a) (a b : V) : W3Tail R a b ≃ W3Tail R b a where
  toFun w := ⟨(w.val.2,w.val.1),(sym _ _).mp w.property.2.2,
    (sym _ _).mp w.property.2.1,(sym _ _).mp w.property.1⟩
  invFun w := ⟨(w.val.2,w.val.1),(sym _ _).mp w.property.2.2,
    (sym _ _).mp w.property.2.1,(sym _ _).mp w.property.1⟩
  left_inv := by rintro ⟨⟨p,q⟩,_⟩; rfl
  right_inv := by rintro ⟨⟨p,q⟩,_⟩; rfl

/-- At a one-label black root, split its actual starting edges into the
common red neighbor, and the seven neighbors black from the other end. -/
def q2ActualNeighborSplit (a b v : V) (hab : ¬R a b)
    (sym : ∀ x y, R x y ↔ R y x) (irr : ∀ x, ¬R x x)
    (hav : R a v) (hbv : R b v) (uniq : ∀ x, R a x → R b x → x=v) :
    {p : V // R a p} ≃ Option {q : RootBlack R b // R a q.val} where
  toFun p := if h : p.val=v then none else some
    ⟨⟨p.val,fun H => hab (H ▸ p.property),fun H => h (uniq p.val p.property ((sym _ _).mp H))⟩,p.property⟩
  invFun p := p.elim ⟨v,hav⟩ (fun x => ⟨x.val.val,x.property⟩)
  left_inv := by
    intro p
    by_cases h : p.val=v
    · exact Subtype.ext (by simp [h])
    · simp [h]
  right_inv := by
    intro p
    cases p with
    | none => simp
    | some q =>
      have h : q.val.val≠v := fun H => q.val.property.2 (H.symm ▸ (sym _ _).mp hbv)
      simp [h]

theorem q2ActualNeighbor_card (a b v : V) (hab : ¬R a b)
    (sym : ∀ x y, R x y ↔ R y x) (irr : ∀ x, ¬R x x)
    (hav : R a v) (hbv : R b v) (uniq : ∀ x, R a x → R b x → x=v)
    (reg : ∀ x : V, (Finset.univ.filter (R x)).card=8) :
    Fintype.card {q : RootBlack R b // R a q.val}=7 := by
  have h := Fintype.card_congr (q2ActualNeighborSplit R a b v hab sym irr hav hbv uniq)
  rw [Fintype.card_option,Fintype.card_subtype] at h
  rw [reg a] at h
  omega

theorem actual_black_w4_affine (a b v : V) (hab : ¬R a b)
    (B : RootBlack R b) (hb : B.val=a)
    (sym : ∀ x y, R x y ↔ R y x) (irr : ∀ x, ¬R x x)
    (tri : ∀ x y z, R x y → R y z → ¬R z x)
    (hav : R a v) (hbv : R b v) (uniq : ∀ x, R a x → R b x → x=v)
    (reg : ∀ x : V, (Finset.univ.filter (R x)).card=8)
    (hrange : ∀ x : RootBlack R b, actualLabel R b x=1 ∨ actualLabel R b x=2 ∨ actualLabel R b x=3)
    (h1 : actualLabel R b B=1) (hE : eps (inside R b) (actualLabel R b) B=1) :
    (Fintype.card (W4Actual R a b):ℤ)=99+(q2Mu R v b:ℤ)+
      ∑ q : {q : RootBlack R b // R a q.val}, eps (inside R b) (actualLabel R b) q.val := by
  classical
  let Q := {q : RootBlack R b // R a q.val}
  let N := {p : V // R a p}
  let e := q2ActualNeighborSplit R a b v hab sym irr hav hbv uniq
  let w (p : N) : ℤ := (Fintype.card (W3Tail R p.val b):ℤ)
  have summ : (Fintype.card (W4Actual R a b):ℤ)=∑ p : N,w p := by
    rw [actual_w4_as_first_sum R a b,Nat.cast_sum]
  rw [summ,←e.symm.sum_comp w,Fintype.sum_option]
  have s0 : w (e.symm none)=15+(q2Mu R v b:ℤ) := by
    change (Fintype.card (W3Tail R v b):ℤ)=_
    rw [actual_red_w3_mu R v b sym ((sym _ _).mp hbv) reg]
    norm_num
  rw [s0]
  have reg' (x : V) : (Finset.univ.filter (fun y : V => R y x)).card=8 := by
    have H : Finset.univ.filter (fun y : V => R y x)=Finset.univ.filter (R x) := by
      ext y; simp only [Finset.mem_filter,Finset.mem_univ,true_and]; exact sym _ _
    rw [H,reg]
  have pt (q : Q) : w (e.symm (some q))=14-(actualLabel R b q.val:ℤ)+eps (inside R b) (actualLabel R b) q.val := by
    change (Fintype.card (W3Tail R q.val.val b):ℤ)=_
    rw [Fintype.card_congr (q2W3Reverse R sym q.val.val b)]
    exact actual_black_w3_affine R b q.val sym tri reg' hrange
  simp_rw [pt]
  have hQ : Fintype.card Q=7 := q2ActualNeighbor_card R a b v hab sym irr hav hbv uniq reg
  have tauEq : (∑ q : Q, actualLabel R b q.val)=q2Tau R b B := by
    unfold q2Tau
    exact (Finset.sum_subtype _ (fun x => by simp only [Finset.mem_filter,Finset.mem_univ,true_and]; exact (sym _ _).trans (by simp [inside,hb]))
      (actualLabel R b)).symm
  have sum14 : (∑ q : Q, (actualLabel R b q.val:ℤ))=14 := by
    rw [←Nat.cast_sum,tauEq,←actual_black_w3_tau R b B sym tri,
      actual_black_w3_affine R b B sym tri reg' hrange,h1,hE]
    norm_num
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,hQ,sum14]
  norm_num <;> omega

#print axioms actual_black_w4_affine
end R39DoubleLedger

