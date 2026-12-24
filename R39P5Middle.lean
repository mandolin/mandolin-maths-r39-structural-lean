module
public import R39P5Capacity
public import R39P56Singleton
@[expose] public section


namespace R39P5Middle
open R39P56Tags R39P56Support
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

/-- Section 6, middle U-single, terminal D=11 saturation.
The four true T singles must all hit the missing double. -/
theorem actual_q1_middle_saturation_no {P Z : Finset V} {beta : V}
    (S : Setup R P Z beta) (T : Finset V) (L : Fin 4 ↪ V)
    (A B : Finset (Fin 5)) (h s t w D : ℕ)
    (hs : A.card=s) (ht : B.card=t)
    (hlo : 11≤D) (h5s : s≤5-h) (h5t : t≤5-h) (hH : h≤3)
    (hw : w≤2) (hW : w=2 → False) (hD : D≤h+s+t+w)
    (hLT : ∀ i, L i∈T)
    (emit : w=1 → ∃ z : V, (T.filter (R z)).card≤3 ∧
      ∀ i : Fin 4, (i.castSucc : Fin 5)∈A → (i.castSucc : Fin 5)∈B → R (L i) z) :
    False := by
  obtain ⟨_,hs5,ht5,hw1,_⟩ :=
    R39P5Capacity.q1_middle_requires_saturated_support h s t w D hlo h5s h5t hH hw hW hD
  have hAu : A=Finset.univ := Finset.eq_univ_of_card A (by simpa [hs] using hs5)
  have hBu : B=Finset.univ := Finset.eq_univ_of_card B (by simpa [ht] using ht5)
  obtain ⟨z,hdeg,hit⟩ := emit hw1
  have hsub : Finset.univ.map L⊆T.filter (R z) := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_filter.mpr ⟨hLT i,(S.sym _ _).mp
      (hit i (by simp [hAu]) (by simp [hBu]))⟩
  have h := (Finset.card_le_card hsub).trans hdeg
  simp at h

#print axioms actual_q1_middle_saturation_no
end R39P5Middle
namespace R39P5Middle
open R39P56Root
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_U_T_hits_le_three (u v c x : V)
    (hUC : R u c) (hx : x∈resid R u v) (hxT : x∉block R u v c)
    (hcap : ∀ a b, a≠b → ¬R a b →
      (Finset.univ.filter (fun z => R a z ∧ R b z)).card≤3) :
    ((block R u v c).filter (R x)).card≤3 := by
  have hne : c≠x := fun h => (Finset.mem_filter.mp hx).2.2.2.1 (h ▸ hUC)
  have hn : ¬R c x := fun h => hxT (Finset.mem_filter.mpr ⟨hx,h⟩)
  apply (Finset.card_le_card ?_).trans (hcap c x hne hn)
  intro z hz
  obtain ⟨hzT,hxz⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hzT).2,hxz⟩

#print axioms actual_U_T_hits_le_three
end R39P5Middle
