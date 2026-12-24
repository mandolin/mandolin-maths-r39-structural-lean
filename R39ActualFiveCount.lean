module
public import R39FiveWalkRotation
@[expose] public section

open scoped BigOperators
namespace R39DoubleLedger
open R39RootBudget R39LayerThree R39RootActual R39CrossActual R39Skeleton
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

def FiveRooted (r : V) := {f : FiveWalk R // f.val 0=r}
def TwoWalk (r x : V) := {a : V // R r a ∧ R a x}
noncomputable instance (r : V) : Fintype (FiveRooted R r) := by unfold FiveRooted; infer_instance
noncomputable instance (r x : V) : Fintype (TwoWalk R r x) := by unfold TwoWalk; infer_instance

def q2FiveRootedSplit (r : V) : FiveRooted R r ≃ (Σ x : V, TwoWalk R r x × W3Tail R x r) where
  toFun f :=
    let h := f.val.property
    ⟨f.val.val 2,⟨⟨f.val.val 1,(by have H : R (f.val.val 0) (f.val.val 1) := h 0; rw [f.property] at H; exact H),h 1⟩,
      ⟨(f.val.val 3,f.val.val 4),h 2,h 3,(by have H : R (f.val.val 4) (f.val.val 0) := h 4; rw [f.property] at H; exact H)⟩⟩⟩
  invFun p :=
    let g : Fin 5 → V := fun i => if i=0 then r else if i=1 then p.2.1.val
      else if i=2 then p.1 else if i=3 then p.2.2.val.1 else p.2.2.val.2
    ⟨⟨g,by
      intro i
      fin_cases i
      · exact p.2.1.property.1
      · exact p.2.1.property.2
      · exact p.2.2.property.1
      · exact p.2.2.property.2.1
      · exact p.2.2.property.2.2⟩,rfl⟩
  left_inv := by
    intro f
    apply Subtype.ext
    apply Subtype.ext
    funext i
    fin_cases i
    · exact f.property.symm
    all_goals rfl
  right_inv := by rintro ⟨x,⟨⟨p,_⟩,⟨⟨q,t⟩,_⟩⟩⟩; rfl

theorem actual_five_rooted_card (r : V) :
    Fintype.card (FiveRooted R r)=∑ x : V, Fintype.card (TwoWalk R r x)*Fintype.card (W3Tail R x r) := by
  rw [Fintype.card_congr (q2FiveRootedSplit R r),Fintype.card_sigma]
  simp_rw [Fintype.card_prod]

theorem actual_rooted_five_658 (r : V)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (reg : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card=8)
    (h36 : Fintype.card V=36)
    (hr : ∀ x : RootBlack R r, actualLabel R r x=1 ∨ actualLabel R r x=2 ∨ actualLabel R r x=3)
    (rows : ∀ x, layerEdges (inside R r) (actualLabel R r) 1 x+actualLabel R r x≤
      layerEdges (inside R r) (actualLabel R r) 3 x+2)
    (h4 : layerCard (actualLabel R r) 1=4) :
    Fintype.card (FiveRooted R r)=658 := by
  classical
  let l := actualLabel R r
  let E := inside R r
  let F := Finset.univ.filter (fun x : V => x≠r ∧ ¬R x r)
  have h27 := actual_root_black_card R r h36 (irr _) (reg r)
  have h56 := actual_root_label_total R r sym irr tri reg
  have deg := actual_degree_add_label R r sym reg
  have sy (a b : RootBlack R r) : E a b ↔ E b a := sym _ _
  obtain ⟨h2,h3,sat⟩ := actual_root_saturation E l sy hr h27 h56 deg rows h4
  have eps0 (q : RootBlack R r) : eps E l q=0 := by
    unfold eps
    have H := sat q
    omega
  let w (x : V) := Fintype.card (TwoWalk R r x)*Fintype.card (W3Tail R x r)
  have nob (x : V) (hx : x∉F) : w x=0 := by
    have hh : x=r ∨ R x r := by
      by_contra! H
      exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,H.1,H.2⟩)
    rcases hh with rfl|H
    · have no : IsEmpty (W3Tail R x x) := ⟨fun qq => tri _ _ _ qq.property.1 qq.property.2.1 qq.property.2.2⟩
      simp [w,Fintype.card_eq_zero]
    · have no : IsEmpty (TwoWalk R r x) := ⟨fun qq => tri _ _ _ qq.property.1 qq.property.2 H⟩
      simp [w,Fintype.card_eq_zero]
  have split : (∑ x : V,w x)=∑ x∈F,w x := (Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => nob x hx)).symm
  have sub : (∑ x∈F,w x)=∑ q : RootBlack R r,w q.val := by
    exact Finset.sum_subtype F (by intro x; simp [F,IsBlackFrom]) w
  have walk2 (q : RootBlack R r) : Fintype.card (TwoWalk R r q.val)=l q := by
    unfold TwoWalk
    rw [Fintype.card_subtype]
    change _=((rootRed R r).filter (fun x => R x q.val)).card
    simp [rootRed,Finset.filter_filter]
  have walk3 (q : RootBlack R r) : Fintype.card (W3Tail R q.val r)=14-l q := by
    rw [Fintype.card_congr (q2W3Reverse R sym q.val r)]
    have H := actual_black_w3_affine R r q sym tri reg hr
    change (Fintype.card (W3Tail R r q.val):ℤ)=14-(l q:ℤ)+eps E l q at H
    rw [eps0 q] at H
    omega
  have point (q : RootBlack R r) :
      w q.val=(if l q=1 then 13 else 0)+(if l q=2 then 24 else 0)+(if l q=3 then 33 else 0) := by
    unfold w
    rw [walk2 q,walk3 q]
    rcases hr q with h|h|h <;> change l q=_ at h <;> rw [h] <;> decide
  rw [actual_five_rooted_card]
  change (∑ x,w x)=658
  rw [split,sub]
  simp_rw [point,Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul]
  change layerCard l 1*13+layerCard l 2*24+layerCard l 3*33=658
  rw [h4,h2,h3]

def q2FiveSplitAll : FiveWalk R ≃ (Σ r : V, FiveRooted R r) where
  toFun f := ⟨f.val 0,⟨f,rfl⟩⟩
  invFun f := f.2.val
  left_inv := by rintro ⟨f,h⟩; rfl
  right_inv := by rintro ⟨r,⟨f,h⟩⟩; cases h; rfl

theorem actual_all_five_23688 (h36 : Fintype.card V=36)
    (h658 : ∀ r : V, Fintype.card (FiveRooted R r)=658) : Fintype.card (FiveWalk R)=23688 := by
  rw [Fintype.card_congr (q2FiveSplitAll R),Fintype.card_sigma]
  simp [h658,h36]

#print axioms actual_rooted_five_658
#print axioms actual_all_five_23688
end R39DoubleLedger

