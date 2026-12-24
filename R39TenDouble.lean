module
public import R39P56Support
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section


namespace R39TenDouble

/-- Quantitative form of the six-single lemma. A,B are the actual four-leaf
neighborhoods of the two centers, L is the leaf support, rs its center edge. -/
def D (A B L : Finset (Fin 4)) (rs sr ss : Bool) : ℕ :=
  A.card+B.card+L.card+(if rs then 1 else 0)+(if sr then 1 else 0)+(if ss then 1 else 0)

def Template (A B L : Finset (Fin 4)) (rs sr ss : Bool) : Prop :=
  (rs=false ∧ A.card=3 ∧ B.card=3 ∧ (A∩B).card=2 ∧
    ((sr=false ∧ ss=false ∧ L=Finset.univ) ∨
     (sr=true ∧ ss=true ∧ L.card=2 ∧ Disjoint L (A∩B)))) ∨
  (rs=true ∧ L=Finset.univ ∧
    ((sr=true ∧ ss=false ∧ A.card=1 ∧ B.card=3) ∨
     (sr=false ∧ ss=true ∧ A.card=3 ∧ B.card=1)))

theorem actual_six_single_ten_double (A B L : Finset (Fin 4)) (rs sr ss : Bool)
    (ha : A.card≤3) (hb : B.card≤3)
    (hk : (A∩B).card≤2)
    (htri : rs=true → Disjoint A B)
    (hsa : sr=true → (A∩L).card+(if rs && ss then 1 else 0)≤1)
    (hsb : ss=true → (B∩L).card+(if rs && sr then 1 else 0)≤1)
    (hLeaf : sr=true → ss=true → Disjoint L (A∩B)) :
    D A B L rs sr ss≤10 ∧ (D A B L rs sr ss=10 → Template A B L rs sr ss) := by
  have h4 (S : Finset (Fin 4)) : S.card≤4 := by simpa using Finset.card_le_univ S
  have l4 := h4 L
  have ua := Finset.card_union_add_card_inter A L
  have uB := Finset.card_union_add_card_inter B L
  have uC := Finset.card_union_add_card_inter A B
  have uD := Finset.card_union_add_card_inter L (A∩B)
  have uE := Finset.card_union_add_card_inter L (A∪B)
  have b1 := h4 (A∪L)
  have b2 := h4 (B∪L)
  have b3 := h4 (A∪B)
  have b4 := h4 (L∪(A∩B))
  have b5 := h4 (L∪(A∪B))
  have full : L.card=4 → L=Finset.univ := fun h => Finset.eq_univ_of_card L (by simpa using h)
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
end R39TenDouble
namespace R39TenDouble
theorem template_left_center_has_supported_leaf (A B L : Finset (Fin 4)) (rs sr ss : Bool)
    (h : Template A B L rs sr ss) (hr : sr=true) : (A∩L).Nonempty := by
  rcases h with ⟨_,hA,hB,hI,hshape⟩|⟨_,hL,hshape⟩
  · rcases hshape with ⟨hF,_,_⟩|⟨_,_,hL,_⟩
    · simp_all
    · have hCard := Finset.card_union_add_card_inter A L
      have h4 : (A∪L).card≤4 := by simpa using Finset.card_le_univ (A∪L)
      apply Finset.card_pos.mp
      omega
  · rcases hshape with ⟨_,_,hA,_⟩|⟨hF,_,_,_⟩
    · rw [hL]
      simpa [Finset.card_pos] using (show 0<A.card by omega)
    · simp_all

theorem template_right_center_has_supported_leaf (A B L : Finset (Fin 4)) (rs sr ss : Bool)
    (h : Template A B L rs sr ss) (hs : ss=true) : (B∩L).Nonempty := by
  rcases h with ⟨_,hA,hB,hI,hshape⟩|⟨_,hL,hshape⟩
  · rcases hshape with ⟨_,hF,_⟩|⟨_,_,hL,_⟩
    · simp_all
    · have hCard := Finset.card_union_add_card_inter B L
      have h4 : (B∪L).card≤4 := by simpa using Finset.card_le_univ (B∪L)
      apply Finset.card_pos.mp
      omega
  · rcases hshape with ⟨_,hF,_,_⟩|⟨_,_,_,hB⟩
    · simp_all
    · rw [hL]
      simpa [Finset.card_pos] using (show 0<B.card by omega)

section Bridge
open R39P56Support R39P56Tags
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

/-- If a center's support double is itself in T, a ten-double template
forces a real red edge inside T via the actual copying rule. -/
theorem actual_left_center_T_double_contradiction {P Z : Finset V} {beta : V}
    (S : Setup R P Z beta) (A B L : Finset (Fin 4)) (rs sr ss : Bool)
    (hTemplate : Template A B L rs sr ss) (hsr : sr=true)
    (T : Finset V) (htblack : ∀ a∈T, ∀ b∈T, ¬R a b)
    (y : V) (hyT : y∈T) (hyZ : y∈Z) (p missing : V) (ty : tag R P y={missing,p})
    (leaf dl yl target : Fin 4 → V)
    (hdata : ∀ i∈A∩L, leaf i∈T ∧ leaf i∈Z ∧ dl i∈Z ∧ yl i∈Z ∧
      ({leaf i,y,dl i,yl i} : Finset V).card=4 ∧
      tag R P (leaf i)={target i} ∧ tag R P (dl i)={target i,p} ∧
      tag R P (yl i)={missing,target i}) :
    False := by
  obtain ⟨i,hi⟩ := template_left_center_has_supported_leaf A B L rs sr ss hTemplate hsr
  obtain ⟨hiT,hiZ,hdZ,hlZ,h4,tLeaf,tD,tL⟩ := hdata i hi
  exact htblack _ hiT _ hyT (actual_copy_support R S (leaf i) (dl i) (yl i) y
    (target i) p missing hiZ hdZ hlZ hyZ h4 tLeaf tD tL ty)
end Bridge

#print axioms template_left_center_has_supported_leaf
#print axioms actual_left_center_T_double_contradiction
end R39TenDouble
