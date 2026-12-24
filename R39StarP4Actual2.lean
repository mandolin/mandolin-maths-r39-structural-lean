module
public import R39MatchingActual
@[expose] public section

namespace R39StarP4Actual
variable {V : Type*} [DecidableEq V]

/-- Extract the partner from actual cross-row degree two in the named
P4+5K2 realization. Every other actual row has degree at most one. -/
theorem actual_p4_private_uniqueness (R : V → V → Prop)
    (P : Fin 3 ↪ V) (zeta : V) (B : Fin 3 → Finset V)
    (row : Fin 3 → V → Finset V) (d : Fin 3 → Fin 3)
    (hrow : ∀ i j y, y ∈ row i (P j) ↔ y ∈ B i ∧ R y (P j))
    (hz : ∀ i j, i ≠ j → zeta∈row i (P j))
    (hunique : ∀ i j, j ≠ d i → (row i (P j)).card ≤ 1)
    (i j : Fin 3) (hij : i ≠ j) (y : V) (hyz : y ≠ zeta)
    (hy : y∈B i) (hyj : R y (P j)) : j = d i := by
  by_contra h
  have hs : ({zeta,y} : Finset V) ⊆ row i (P j) := by
    intro z hz'
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz'
    rcases hz' with h0|h0
    · subst z; exact hz i j hij
    · subst z; exact (hrow i j y).mpr ⟨hy,hyj⟩
  have h2 := Finset.card_le_card hs
  simp only [Finset.card_pair (Ne.symm hyz)] at h2
  have h1 := hunique i j h
  omega

#print axioms actual_p4_private_uniqueness
end R39StarP4Actual
namespace R39StarP4Actual
variable {V : Type*} [DecidableEq V]

theorem actual_star_private_p4_no
    (R : V → V → Prop) (P : Fin 3 ↪ V) (root zeta : V)
    (B : Fin 3 → Finset V) (row : Fin 3 → V → Finset V)
    (d : Fin 3 → Fin 3) (x : Fin 3 → V)
    (hcols : ∀ i y, y∈B i ↔ R y (P i) ∧ y≠root)
    (hrow : ∀ i j y, y∈row i (P j) ↔ y∈B i ∧ R y (P j))
    (hz : ∀ i j, i ≠ j → zeta∈row i (P j))
    (hd : ∀ i, d i≠i)
    (hx : ∀ i, x i≠zeta ∧ x i∈row i (P (d i)))
    (hactualRowShape : ∀ i j, i≠j → j≠d i → row i (P j) = {zeta}) :
    False := by
  have hP4 (i j : Fin 3) (hij : i≠j) (y : V)
      (hyz : y≠zeta) (hyB : y∈B i) (hyj : R y (P j)) : j=d i := by
    by_contra hj
    have hyrow := (hrow i j y).mpr ⟨hyB,hyj⟩
    rw [hactualRowShape i j hij hj] at hyrow
    exact hyz (Finset.mem_singleton.mp hyrow)
  have hX (i : Fin 3) : x i ≠ zeta ∧ R (x i) (P i) ∧ R (x i) (P (d i)) := by
    have ⟨hB,hr⟩ := (hrow i (d i) (x i)).mp (hx i).2
    exact ⟨(hx i).1,((hcols i (x i)).mp hB).1,hr⟩
  have hinv : Function.Involutive d := by
    intro i
    have hrowOld := (hrow i (d i) (x i)).mp (hx i).2
    have hcolsOld := (hcols i (x i)).mp hrowOld.1
    have hbnew := (hcols (d i) (x i)).mpr ⟨hrowOld.2,hcolsOld.2⟩
    exact (hP4 (d i) i (hd i) (x i) (hx i).1 hbnew hcolsOld.1).symm
  have hfinite : ∀ f : Fin 3 → Fin 3, (∀ i, f i ≠ i) →
      (∀ i, f (f i)=i) → False := by decide
  exact hfinite d hd hinv

#print axioms actual_star_private_p4_no
end R39StarP4Actual
