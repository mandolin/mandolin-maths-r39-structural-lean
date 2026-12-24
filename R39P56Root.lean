module
public import R39P56Support
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section


namespace R39P56Root
open R39P56Support
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

def left (alpha C : V) := (Finset.univ.filter (R alpha)).erase C
def right (beta C : V) := (Finset.univ.filter (R beta)).erase C
def resid (alpha beta : V) := Finset.univ.filter (fun x => x≠alpha ∧ x≠beta ∧ ¬R alpha x ∧ ¬R beta x)
def block (alpha beta C : V) := (resid R alpha beta).filter (R C)

theorem actual_single_root_setup (alpha beta C : V)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (hab : ¬R alpha beta) (hAC : R alpha C) (hBC : R beta C)
    (uniq : ∀ x, R alpha x → R beta x → x=C) :
    Setup R (left R alpha C) (resid R alpha beta) beta := by
  constructor
  · exact sym
  · exact irr
  · exact tri
  · exact h9
  · have h := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hAC⟩)
    change (left R alpha C).card+1=_ at h
    rw [h8] at h
    omega
  · intro x hx y hy hr
    have hx' := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
    have hy' := (Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).2
    exact tri _ _ _ hx' hr ((sym _ _).mp hy')
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_filter.mp hx).2.2.2.1 ((Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).2)
  · intro h
    exact hab ((Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2)
  · intro h
    exact (Finset.mem_filter.mp h).2.2.1 rfl
  · intro x hx
    rcases Finset.mem_union.mp hx with hz|hp
    · change x∈Finset.univ.filter (fun x : V => x≠alpha ∧ x≠beta ∧ ¬R alpha x ∧ ¬R beta x) at hz
      exact (Finset.mem_filter.mp hz).2.2.2.2
    · intro h
      change x∈(Finset.univ.filter (R alpha)).erase C at hp
      have ⟨hn,hm⟩ := Finset.mem_erase.mp hp
      exact hn (uniq _ (Finset.mem_filter.mp hm).2 h)

theorem actual_single_root_T_exact (alpha beta C : V)
    (hne : alpha≠beta)
    (sym : ∀ a b, R a b ↔ R b a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (hAC : R alpha C) (hBC : R beta C) :
    (block R alpha beta C).card=6 ∧
      (∀ x∈block R alpha beta C, ∀ y∈block R alpha beta C, ¬R x y) := by
  have hN : Finset.univ.filter (R C) = insert alpha (insert beta (block R alpha beta C)) := by
    ext x
    simp only [block,resid,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    constructor
    · intro hx
      by_cases hXA : x=alpha
      · exact Or.inl hXA
      by_cases hXB : x=beta
      · exact Or.inr (Or.inl hXB)
      exact Or.inr (Or.inr ⟨⟨hXA,hXB,
        (fun h => tri _ _ _ hAC hx ((sym _ _).mp h)),
        (fun h => tri _ _ _ hBC hx ((sym _ _).mp h))⟩,hx⟩)
    · rintro (rfl|rfl|⟨_,h⟩)
      · exact (sym _ _).mp hAC
      · exact (sym _ _).mp hBC
      · exact h
  have h0 (x : V) (hx : x∈block R alpha beta C) : x≠alpha ∧ x≠beta :=
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1,
      (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.2.1⟩
  have ha : alpha∉insert beta (block R alpha beta C) := by
    intro h
    rcases Finset.mem_insert.mp h with hh|hh
    · exact hne hh
    · exact (h0 _ hh).1 rfl
  have hb : beta∉block R alpha beta C := fun h => (h0 _ h).2 rfl
  have H := h8 C
  rw [hN,Finset.card_insert_of_notMem ha,Finset.card_insert_of_notMem hb] at H
  refine ⟨by omega,?_⟩
  intro x hx y hy h
  exact tri _ _ _ (Finset.mem_filter.mp hx).2 h ((sym _ _).mp (Finset.mem_filter.mp hy).2)

#print axioms actual_single_root_setup
#print axioms actual_single_root_T_exact
end R39P56Root
namespace R39P56Root
open R39P56Tags
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_resid_nineteen (alpha beta C : V)
    (hne : alpha≠beta) (hab : ¬R alpha beta)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (h36 : Fintype.card V=36) (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (hAC : R alpha C) (hBC : R beta C)
    (uniq : ∀ x, R alpha x → R beta x → x=C) :
    (resid R alpha beta).card=19 := by
  let A := Finset.univ.filter (R alpha)
  let B := Finset.univ.filter (R beta)
  let Z := resid R alpha beta
  have hi : A∩B={C} := by
    ext x
    simp only [A,B,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨fun h => uniq x h.1 h.2,by rintro rfl; exact ⟨hAC,hBC⟩⟩
  have hnBA : ¬R beta alpha := fun h => hab ((sym _ _).mp h)
  have hUa : alpha∉A∪B := by simp [A,B,irr,hnBA]
  have hUb : beta∉A∪B := by simp [A,B,irr,hab]
  have hU : insert beta (insert alpha (A∪B)) = Finset.univ \ Z := by
    classical
    ext x
    simp only [A,B,Z,resid,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_insert,
      Finset.mem_union,Finset.mem_filter]
    tauto
  have hC := congrArg Finset.card hU
  have hh := Finset.card_union_add_card_inter A B
  change (A∪B).card+(A∩B).card=A.card+B.card at hh
  have hA : A.card=8 := h8 alpha
  have hB : B.card=8 := h8 beta
  rw [hi,Finset.card_singleton,hA,hB] at hh
  rw [Finset.card_insert_of_notMem (by simp [hne.symm,hUb]),Finset.card_insert_of_notMem hUa,
    Finset.card_sdiff,Finset.inter_univ,Finset.card_univ,h36] at hC
  change Z.card=19
  omega

theorem actual_double_inventory_from_row_total (P Z : Finset V) (m q : ℕ)
    (hn : Z.card=19)
    (hlabel : ∀ w∈Z, (tag R P w).card=1 ∨ (tag R P w).card=2 ∨ (tag R P w).card=3)
    (hX : (Z.filter (fun w => (tag R P w).card=1)).card=4+q)
    (htotal : (∑ w∈Z,(tag R P w).card)+m=73) :
    (Z.filter (fun w => (tag R P w).card=2)).card=m-24-2*q := by
  classical
  let f (w : V) := (tag R P w).card
  let X := (Z.filter (fun w => f w=1)).card
  let D := (Z.filter (fun w => f w=2)).card
  let V3 := (Z.filter (fun w => f w=3)).card
  have htotal' : X+2*D+3*V3=(∑ w∈Z,f w) := by
    simp only [X,D,V3,Finset.card_filter]
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w hw
    rcases hlabel w hw with hh|hh|hh <;> change f w=_ at hh <;> simp [hh]
  have hcount : X+D+V3=Z.card := by
    simp only [X,D,V3,Finset.card_filter]
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    simpa only [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] using
      (show (∑ w∈Z, ((if f w=1 then 1 else 0)+(if f w=2 then 1 else 0)+(if f w=3 then 1 else 0))) =
        ∑ _w∈Z, (1:ℕ) from Finset.sum_congr rfl (by
          intro w hw
          rcases hlabel w hw with hh|hh|hh <;> change f w=_ at hh <;> simp [hh]))
  change X=4+q at hX
  change (∑ w∈Z,f w)+m=73 at htotal
  change D=m-24-2*q
  omega

#print axioms actual_resid_nineteen
#print axioms actual_double_inventory_from_row_total
end R39P56Root
