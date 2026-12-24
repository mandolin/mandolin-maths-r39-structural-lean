module
public import R39Q2ActualTripleNames
public import R39Q1TripleRow
@[expose] public section

namespace R39DoubleLedger
open R39P56Tags R39P56Support
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

/-- Count distinct actual doubles hitting a specified row by their other
label, along with an arbitrary distinct set of nondoubles already in it. -/
theorem actual_row_lower_by_companions {P Z : Finset V} {beta : V} (S : Setup R P Z beta)
    (p : V) (J W : Finset V)
    (hJ : ∀ j∈J, j≠p ∧ HasDouble R P Z p j)
    (hW : ∀ w∈W, w∈Z ∧ p∈tag R P w ∧ (tag R P w).card≠2) :
    J.card+W.card≤(Z.filter (R p)).card := by
  classical
  have H (j : {x // x∈J}) : ∃ y, y∈Z ∧ tag R P y={p,j.val} := (hJ j.val j.property).2
  choose f hf ht using H
  let lab : {x // x∈J} ↪ V := ⟨f,by
    intro a b E
    apply Subtype.ext
    have ha : a.val∈tag R P (f b) := by rw [←E,ht]; simp
    rw [ht,Finset.mem_insert,Finset.mem_singleton] at ha
    exact ha.elim (fun H => ((hJ a.val a.property).1 H).elim) id⟩
  let D := Finset.univ.map lab
  have hD : D.card=J.card := by rw [Finset.card_map,Finset.card_univ,Fintype.card_coe]
  have hd (d : V) (hd : d∈D) : d∈Z ∧ p∈tag R P d ∧ (tag R P d).card=2 := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hd
    change f a∈Z ∧ p∈tag R P (f a) ∧ (tag R P (f a)).card=2
    rw [ht]
    exact ⟨hf a,by simp,Finset.card_pair (hJ a.val a.property).1.symm⟩
  have dis : Disjoint D W := Finset.disjoint_left.mpr (fun d h₁ h₂ => (hW d h₂).2.2 (hd d h₁).2.2)
  have sub : D∪W ⊆ Z.filter (R p) := by
    intro d hh
    have H : d∈Z ∧ p∈tag R P d := (Finset.mem_union.mp hh).elim
      (fun H => ⟨(hd d H).1,(hd d H).2.1⟩) (fun H => ⟨(hW d H).1,(hW d H).2.1⟩)
    exact Finset.mem_filter.mpr ⟨H.1,(S.sym d p).mp (Finset.mem_filter.mp H.2).2⟩
  have hcard := Finset.card_le_card sub
  rwa [Finset.card_union_of_disjoint dis,hD] at hcard

#print axioms actual_row_lower_by_companions
end R39DoubleLedger
