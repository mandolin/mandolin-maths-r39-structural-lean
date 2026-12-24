module
public import R39Q2ActualW4
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace R39DoubleLedger
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

def FiveWalk := {f : Fin 5 → V // ∀ i : Fin 5, R (f i) (f (i+1))}
def FiveCanonical := {f : FiveWalk R // ∀ i : Fin 5, f.val 0≤f.val i}

noncomputable instance : Fintype (FiveWalk R) := by unfold FiveWalk; infer_instance
noncomputable instance : Fintype (FiveCanonical R) := by unfold FiveCanonical; infer_instance

theorem actual_five_walk_injective (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a) (f : FiveWalk R) : Function.Injective f.val := by
  have e0 : R (f.val 0) (f.val 1) := f.property 0
  have e1 : R (f.val 1) (f.val 2) := f.property 1
  have e2 : R (f.val 2) (f.val 3) := f.property 2
  have e3 : R (f.val 3) (f.val 4) := f.property 3
  have e4 : R (f.val 4) (f.val 0) := f.property 4
  intro i j e
  fin_cases i <;> fin_cases j <;> first | rfl | grind

def fiveRot (f : FiveWalk R) (j : Fin 5) : FiveWalk R :=
  ⟨fun i => f.val (i+j),fun i => by
    have H : (i+1)+j=(i+j)+1 := (by decide : ∀ i j : Fin 5, (i+1)+j=(i+j)+1) i j
    change R (f.val (i+j)) (f.val ((i+1)+j))
    rw [H]
    exact f.property (i+j)⟩

theorem fiveRot_zero (f : FiveWalk R) (j : Fin 5) : (fiveRot R f j).val 0=f.val j := by
  change f.val (0+j)=f.val j
  rw [(by decide : ∀ j : Fin 5, 0+j=j) j]

theorem fiveRot_comp_cancel (f : FiveWalk R) (j : Fin 5) :
      fiveRot R (fiveRot R f j) (0-j)=f ∧ fiveRot R (fiveRot R f (0-j)) j=f := by
  have H : ∀ i j : Fin 5, (i+(0-j))+j=i ∧ (i+j)+(0-j)=i := by decide
  constructor <;> apply Subtype.ext <;> funext i
  · change f.val ((i+(0-j))+j)=f.val i
    rw [(H i j).1]
  · change f.val ((i+j)+(0-j))=f.val i
    rw [(H i j).2]

theorem actual_five_exists_minimum (f : FiveWalk R) : ∃ j : Fin 5, ∀ i, f.val j≤f.val i := by
  let T := Finset.univ.image f.val
  have non : T.Nonempty := ⟨f.val 0,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (Finset.min'_mem T non)
  exact ⟨j,fun i => hj.symm ▸ Finset.min'_le T _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩

noncomputable def actual_five_min_index (f : FiveWalk R) : Fin 5 :=
  Classical.choose (actual_five_exists_minimum R f)

theorem actual_five_min_index_spec (f : FiveWalk R) :
    ∀ i, f.val (actual_five_min_index R f)≤f.val i := Classical.choose_spec (actual_five_exists_minimum R f)

noncomputable def actual_five_rotation_equiv
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a) :
    FiveWalk R ≃ (Fin 5 × FiveCanonical R) where
  toFun f :=
    let j := actual_five_min_index R f
    ⟨j,⟨fiveRot R f j,fun i => by
      rw [fiveRot_zero]
      exact actual_five_min_index_spec R f (i+j)⟩⟩
  invFun z := fiveRot R z.2.val (0-z.1)
  left_inv f := (fiveRot_comp_cancel R f _).1
  right_inv p := by
    obtain ⟨j,g⟩ := p
    let f := fiveRot R g.val (0-j)
    have H : fiveRot R f j=g.val := (fiveRot_comp_cancel R g.val j).2
    have mn : ∀ i : Fin 5, f.val j≤f.val i := by
      intro i
      have e : f.val j=g.val.val 0 := (fiveRot_zero R f j).symm.trans (congrArg (fun w : FiveWalk R => w.val 0) H)
      rw [e]
      change g.val.val 0≤g.val.val (i+(0-j))
      exact g.property _
    have eq : actual_five_min_index R f=j :=
      actual_five_walk_injective R sym irr tri f
        (le_antisymm (actual_five_min_index_spec R f j) (mn _))
    apply Prod.ext
    · exact eq
    · apply Subtype.ext
      change fiveRot R f (actual_five_min_index R f)=g.val
      rw [eq,H]

theorem actual_directed_five_walks_multiple_of_five
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a) :
    5 ∣ Fintype.card (FiveWalk R) := by
  rw [Fintype.card_congr (actual_five_rotation_equiv R sym irr tri),Fintype.card_prod,Fintype.card_fin]
  exact dvd_mul_right _ _

#print axioms actual_directed_five_walks_multiple_of_five
end R39DoubleLedger

