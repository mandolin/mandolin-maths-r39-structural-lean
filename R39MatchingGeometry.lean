module
public import R39Skeleton
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section

open scoped BigOperators
namespace R39MatchingGeometry
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The outside black-neighbor covering argument for an actual seven-edge matching.
A shared choice is precisely a compatible family of forced bits. -/
theorem hit_at_least_three
    (s : W → Fin 7 → Option Bool) (red : W → W → Prop) [DecidableRel red]
    (w : W)
    (hshared : ∀ z : W, z ≠ w → (∃ f : Fin 7 → Bool,
      (∀ i b, s w i = some b → f i = b) ∧
      (∀ i b, s z i = some b → f i = b)) → red w z)
    (hcap : ∀ i b, (Finset.univ.filter
      (fun z : W => s z i = some b)).card ≤ 6)
    (hW : Fintype.card W = 20)
    (hloop : ¬red w w)
    (hdegree : (Finset.univ.filter (red w)).card +
      (Finset.univ.filter (fun i => s w i ≠ none)).card = 8) :
    3 ≤ (Finset.univ.filter (fun i => s w i ≠ none)).card := by
  let I := Finset.univ.filter (fun i => s w i ≠ none)
  let B := (Finset.univ.filter (fun z : W => ¬red w z)).erase w
  let C : Fin 7 → Finset W := fun i =>
    (Finset.univ.filter (fun z : W => s z i = some (!(s w i).getD false)))
  have hC (i : Fin 7) : (C i).card ≤ 6 := hcap i _
  have hsub : B ⊆ I.biUnion C := by
    intro z hz
    have hzw := (Finset.mem_erase.mp hz).1
    have hblack := (Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).2
    by_contra hn
    apply hblack
    apply hshared z hzw
    refine ⟨fun i => (s w i).getD ((s z i).getD false), ?_, ?_⟩
    · intro i b hb
      simp [hb]
    · intro i b hb
      cases hi : s w i with
      | none => simp [hi, hb]
      | some c =>
        have hc : c = b := by
          by_contra h
          have hncb : b = Bool.not c := by cases c <;> cases b <;> simp_all
          apply hn
          exact Finset.mem_biUnion.mpr ⟨i, by simp [I,hi],
            by simp [C,hi,hb,hncb]⟩
        simpa [hi] using hc
  have hB : B.card = 11 + I.card := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset W)) (red w)
    rw [Finset.card_univ,hW] at hsum
    have hw : w ∈ (Finset.univ.filter (fun z : W => ¬red w z)) := by simp [hloop]
    have hErase := Finset.card_erase_add_one hw
    change B.card + 1 = _ at hErase
    change (Finset.univ.filter (red w)).card + I.card = 8 at hdegree
    omega
  have hbc := Finset.card_le_card hsub
  have hsum := Finset.card_biUnion_le (s := I) (t := C)
  have hsum' : (∑ i ∈ I, (C i).card) ≤ ∑ _i ∈ I, 6 :=
    Finset.sum_le_sum (fun i _ => hC i)
  have hf : (∑ _i ∈ I, (6 : ℕ)) = 6 * I.card := by simp [Nat.mul_comm]
  have hsum'' : (∑ i ∈ I, (C i).card) ≤ 6 * I.card :=
    (Finset.sum_le_sum (fun i _ => hC i)).trans (le_of_eq hf)
  change 3 ≤ I.card
  omega
#print axioms hit_at_least_three
end R39MatchingGeometry

namespace R39MatchingGeometry
variable {W : Type*} [Fintype W] [DecidableEq W]

theorem hit_sum_exact (s : W → Fin 7 → Option Bool)
    (hcap : ∀ i b, (Finset.univ.filter
      (fun z : W => s z i = some b)).card = 6) :
    (∑ w : W, (Finset.univ.filter (fun i => s w i ≠ none)).card) = 84 := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have hs (i : Fin 7) : (∑ w : W, if s w i ≠ none then 1 else 0) = 12 := by
    have ht := hcap i true
    have hf := hcap i false
    simp only [Finset.card_filter] at ht hf
    have hsplit : (∑ w : W, if s w i ≠ none then 1 else 0) =
        (∑ w : W, if s w i = some true then 1 else 0) +
        (∑ w : W, if s w i = some false then 1 else 0) := by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro w _
      cases h : s w i with
      | none => simp
      | some b => cases b <;> simp
    omega
  simp only [hs, Finset.sum_const]
  decide

theorem hit_upper_of_two_sides (s : W → Fin 7 → Option Bool) (w : W)
    (htrue : (Finset.univ.filter (fun i => s w i = some true)).card ≤ 3)
    (hfalse : (Finset.univ.filter (fun i => s w i = some false)).card ≤ 3) :
    (Finset.univ.filter (fun i => s w i ≠ none)).card ≤ 6 := by
  have h : (Finset.univ.filter (fun i => s w i ≠ none)) =
      (Finset.univ.filter (fun i => s w i = some true)) ∪
      (Finset.univ.filter (fun i => s w i = some false)) := by
    ext i
    cases hi : s w i with
    | none => simp [hi]
    | some b => cases b <;> simp [hi]
  rw [h]
  exact (Finset.card_union_le _ _).trans (by omega)

#print axioms hit_sum_exact
#print axioms hit_upper_of_two_sides
end R39MatchingGeometry
