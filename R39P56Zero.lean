module
public import R39TenDouble
@[expose] public section


namespace R39P56Zero
open R39P56Support R39P56Tags
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_three_missing_double_count {P Z : Finset V} {beta : V} (S : Setup R P Z beta)
    (F A : Finset V) (hFZ : F⊆Z) (hA : A.card≤3)
    (hT : ∀ w∈F, (tag R P w).card=2 ∧ tag R P w⊆A) :
    F.card≤3 := by
  have hi : ∀ w∈F, ∀ z∈F, ¬R w z := by
    intro w hw z hz
    have hsub : tag R P w∪tag R P z ⊆ A :=
      Finset.union_subset (hT w hw).2 (hT z hz).2
    have hu := (Finset.card_le_card hsub).trans hA
    have H := Finset.card_union_add_card_inter (tag R P w) (tag R P z)
    rw [(hT w hw).1,(hT z hz).1] at H
    obtain ⟨a,ha⟩ : (tag R P w∩tag R P z).Nonempty := Finset.card_pos.mp (by omega)
    exact shared_tag_black R P w z a S.sym S.tri
      (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp ha).2
  have h :=
    actual_label_union_ge R beta F P S.sym (S.irr _) S.h9 S.p7
      (S.disj.mono_left hFZ) (fun h => S.betaZ (hFZ h)) S.betaP hi S.pBlack
      (by intro a ha; exact S.betaBlack a (Finset.mem_union.mp ha |>.elim
        (fun h => Finset.mem_union_left _ (hFZ h)) (Finset.mem_union_right _)))
  have hsub : F.biUnion (tag R P) ⊆ A := by
    intro a ha
    obtain ⟨w,hw,hat⟩ := Finset.mem_biUnion.mp ha
    exact (hT w hw).2 hat
  exact h.trans ((Finset.card_le_card hsub).trans hA)

theorem actual_p5_zero_single_capacity (L A B C : Finset (Fin 4))
    (hAL : A⊆L) (hBL : B⊆L) (hCL : C⊆L)
    (hAB : Disjoint A B) (hBC : Disjoint B C)
    (D missing m : ℕ)
    (hmissing : missing≤3)
    (hcount : D≤A.card+B.card+C.card+missing)
    (hm : 37≤m) (hD : D=m-24) : False := by
  have hAB' : A.card+B.card≤L.card := by
    rw [←Finset.card_union_of_disjoint hAB]
    exact Finset.card_le_card (Finset.union_subset hAL hBL)
  have hL : L.card≤4 := by simpa using Finset.card_le_univ L
  have hC := Finset.card_le_card hCL
  omega

/-- For P6 q=0, the exact two blocked supports of a missing double give
the same capacity obstruction; no assumption on b1 is used here. -/
theorem actual_p6_zero_single_capacity (A B C : Finset (Fin 4))
    (hAB : Disjoint A B)
    (D missing m : ℕ) (hmissing : missing≤3)
    (hcount : D≤A.card+B.card+C.card+missing)
    (hm : 37≤m) (hD : D=m-24) : False := by
  have h1 : (A∪B).card≤4 := by simpa using Finset.card_le_univ (A∪B)
  rw [Finset.card_union_of_disjoint hAB] at h1
  have h2 : C.card≤4 := by simpa using Finset.card_le_univ C
  omega

#print axioms actual_three_missing_double_count
#print axioms actual_p5_zero_single_capacity
#print axioms actual_p6_zero_single_capacity
end R39P56Zero
namespace R39P56Zero
open R39P56Tags
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

/-- In a P5 with exactly two U singles, any choice of the lone missing
target among the three path rows forces a T-support double. -/
theorem p5_two_singles_create_T_support
    {P T : Finset V} (a b c x y missing p q : V)
    (hA : a≠b) (hB : a≠c) (hC : b≠c)
    (hx : x∈T) (hy : y∈T)
    (tx : tag R P x={a,b}) (ty : tag R P y={b,c})
    (hset : ({missing,p,q} : Finset V)={a,b,c}) :
    ∃ z∈T, tag R P z={missing,p} ∨ tag R P z={missing,q} := by
  have hm : missing∈({a,b,c} : Finset V) := by rw [←hset]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  have select (t : V) (ht : t∈({a,b,c} : Finset V)) (hne : t≠missing) : t=p ∨ t=q := by
    rw [←hset] at ht
    simpa [hne] using ht
  rcases hm with rfl|rfl|rfl
  · rcases select b (by simp) hA.symm with rfl|rfl
    · exact ⟨x,hx,Or.inl tx⟩
    · exact ⟨x,hx,Or.inr tx⟩
  · rcases select a (by simp) hA with rfl|rfl
    · exact ⟨x,hx,Or.inl (by rw [tx,Finset.pair_comm])⟩
    · exact ⟨x,hx,Or.inr (by rw [tx,Finset.pair_comm])⟩
  · rcases select b (by simp) hC with rfl|rfl
    · exact ⟨y,hy,Or.inl (by rw [ty,Finset.pair_comm])⟩
    · exact ⟨y,hy,Or.inr (by rw [ty,Finset.pair_comm])⟩

theorem p5_q2_numerical_contradiction (m D : ℕ)
    (hm : 38≤m) (hD : D=m-28) (hTcap : D≤9) : False := by omega

#print axioms p5_two_singles_create_T_support
#print axioms p5_q2_numerical_contradiction
end R39P56Zero
