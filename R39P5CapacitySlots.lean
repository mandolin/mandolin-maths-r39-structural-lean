module
public import R39CapacitySlotTag
@[expose] public section


namespace R39SelectedRoot
open R39LowClassification R39EightTwoExtras R39BOneOverlap R39StarSlot

theorem right_isolated_p5_modes (a b : Slot×Slot) (h : TwoDescription a b .p5)
    (isolate : ∀ i : Slot, (i,none)∉M a b) :
    ∃ i j : Fin 6, i≠j ∧
      ((a=(none,some i) ∧ b=(none,some j)) ∨
       (a=(none,some i) ∧ b=(some i,some j)) ∨
       (b=(none,some i) ∧ a=(some i,some j))) := by
  have ha : a.2≠none := by
    intro hh
    exact isolate a.1 (by simp [M,←hh])
  have hb : b.2≠none := by
    intro hh
    exact isolate b.1 (by simp [M,←hh])
  obtain ⟨i,j,k,hij,H⟩ := h
  rcases H with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨hki,H⟩
  · exact ⟨i,j,hij,Or.inl ⟨rfl,rfl⟩⟩
  · exact (ha rfl).elim
  · rcases H with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨i,k,hki.symm,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · exact ⟨i,k,hki.symm,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
    · exact (ha rfl).elim
    · exact (hb rfl).elim

theorem p5_columns_star (i j : Fin 6) (hn : i≠j) :
    let C := M (none,some i) (none,some j)
    col C none=∅ ∧ col C (some i)={none,some i} ∧ col C (some j)={none,some j} ∧
      ∀ x : Fin 6, x≠i → x≠j → col C (some x)={some x} := by
  dsimp only
  simp only [col,M]
  refine ⟨?_,?_,?_,?_⟩
  · ext y; simp [R39MuStraight.mem_matchingSix]
  · ext y; cases y <;> simp [R39MuStraight.mem_matchingSix,hn,or_comm]
  · ext y; cases y <;> simp [R39MuStraight.mem_matchingSix,hn.symm,or_comm]
  · intro x hx hx'; ext y; cases y <;> simp [R39MuStraight.mem_matchingSix,hx,hx']

theorem p5_columns_chain (i j : Fin 6) (hn : i≠j) :
    let C := M (none,some i) (some i,some j)
    col C none=∅ ∧ col C (some i)={none,some i} ∧ col C (some j)={some i,some j} ∧
      ∀ x : Fin 6, x≠i → x≠j → col C (some x)={some x} := by
  dsimp only
  simp only [col,M]
  refine ⟨?_,?_,?_,?_⟩
  · ext y; simp [R39MuStraight.mem_matchingSix]
  · ext y; cases y <;> simp [R39MuStraight.mem_matchingSix,hn,or_comm]
  · ext y; cases y <;> simp [R39MuStraight.mem_matchingSix,hn.symm,or_comm]
  · intro x hx hx'; ext y; cases y <;> simp [R39MuStraight.mem_matchingSix,hx,hx']

#print axioms right_isolated_p5_modes
#print axioms p5_columns_star
#print axioms p5_columns_chain
end R39SelectedRoot
