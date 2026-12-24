module
public import R39Q2AuxCount
public import R39Q2SupportCount
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section


namespace R39ActualTenDouble
variable {V : Type} [LinearOrder V]

/-- Quantitative form of the six-single lemma. A,B are the actual four-leaf
neighborhoods of the two centers, L is the leaf support, rs its center edge. -/
def D (A B L : Finset V) (rs sr ss : Bool) : ℕ :=
  A.card+B.card+L.card+(if rs then 1 else 0)+(if sr then 1 else 0)+(if ss then 1 else 0)

def Template (W A B L : Finset V) (rs sr ss : Bool) : Prop :=
  (rs=false ∧ A.card=3 ∧ B.card=3 ∧ (A∩B).card=2 ∧
    ((sr=false ∧ ss=false ∧ L=W) ∨
     (sr=true ∧ ss=true ∧ L.card=2 ∧ Disjoint L (A∩B)))) ∨
  (rs=true ∧ L=W ∧
    ((sr=true ∧ ss=false ∧ A.card=1 ∧ B.card=3) ∨
     (sr=false ∧ ss=true ∧ A.card=3 ∧ B.card=1)))

theorem actual_six_single_ten_double (W A B L : Finset V) (rs sr ss : Bool)
    (hW : W.card=4) (hAW : A⊆W) (hBW : B⊆W) (hLW : L⊆W)
    (ha : A.card≤3) (hb : B.card≤3)
    (hk : (A∩B).card≤2)
    (htri : rs=true → Disjoint A B)
    (hsa : sr=true → (A∩L).card+(if rs && ss then 1 else 0)≤1)
    (hsb : ss=true → (B∩L).card+(if rs && sr then 1 else 0)≤1)
    (hLeaf : sr=true → ss=true → Disjoint L (A∩B)) :
    D A B L rs sr ss≤10 ∧ (D A B L rs sr ss=10 → Template W A B L rs sr ss) := by
  have h4 (S : Finset V) (h : S⊆W) : S.card≤4 := hW ▸ Finset.card_le_card h
  have l4 := h4 L hLW
  have ua := Finset.card_union_add_card_inter A L
  have uB := Finset.card_union_add_card_inter B L
  have uC := Finset.card_union_add_card_inter A B
  have uD := Finset.card_union_add_card_inter L (A∩B)
  have uE := Finset.card_union_add_card_inter L (A∪B)
  have b1 := h4 (A∪L) (Finset.union_subset hAW hLW)
  have b2 := h4 (B∪L) (Finset.union_subset hBW hLW)
  have b3 := h4 (A∪B) (Finset.union_subset hAW hBW)
  have b4 := h4 (L∪(A∩B)) (Finset.union_subset hLW ((Finset.inter_subset_left).trans hAW))
  have b5 := h4 (L∪(A∪B)) (Finset.union_subset hLW (Finset.union_subset hAW hBW))
  have full : L.card=4 → L=W := fun h => Finset.eq_of_subset_of_card_le hLW (by omega)
  cases rs <;> cases sr <;> cases ss
  all_goals simp only [Bool.false_eq_true,Bool.true_eq_false,if_false,if_true,Bool.false_and,
    Bool.true_and, Bool.coe_false,Bool.coe_true, false_implies, true_implies, D,Template,
    false_and,true_and,and_false,and_true,false_or,or_false] at htri hsa hsb hLeaf ⊢
  · constructor
    · omega
    · intro h
      exact ⟨by omega,by omega,by omega,full (by omega)⟩
  · constructor <;> omega
  · constructor <;> omega
  · have hz : (L∩(A∩B)).card=0 := by simp [Finset.disjoint_iff_inter_eq_empty.mp hLeaf]
    constructor
    · omega
    · intro h
      exact ⟨by omega,by omega,by omega,by omega,hLeaf⟩
  · have hz : (A∩B).card=0 := by simp [Finset.disjoint_iff_inter_eq_empty.mp htri]
    constructor <;> omega
  · have hz : (A∩B).card=0 := by simp [Finset.disjoint_iff_inter_eq_empty.mp htri]
    constructor
    · omega
    · intro h
      exact ⟨full (by omega),by omega,by omega⟩
  · have hz : (A∩B).card=0 := by simp [Finset.disjoint_iff_inter_eq_empty.mp htri]
    constructor
    · omega
    · intro h
      exact ⟨full (by omega),by omega,by omega⟩
  · have hz : (A∩B).card=0 := by simp [Finset.disjoint_iff_inter_eq_empty.mp htri]
    have ha0 : (A∩L).card=0 := by omega
    have hb0 : (B∩L).card=0 := by omega
    have h0 : (L∩(A∪B)).card=0 := by
      rw [Finset.inter_union_distrib_left]
      have ha' : L∩A=∅ := by rw [Finset.inter_comm]; exact Finset.card_eq_zero.mp ha0
      have hb' : L∩B=∅ := by rw [Finset.inter_comm]; exact Finset.card_eq_zero.mp hb0
      simp [ha',hb']
    constructor <;> omega


#print axioms actual_six_single_ten_double
end R39ActualTenDouble
