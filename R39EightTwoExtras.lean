module
public import R39LowClassification
public import R39MuConnection
@[expose] public section


namespace R39EightTwoExtras
open R39LowClassification
variable {α : Type*} [DecidableEq α]

theorem exact_two_extra {M S : Finset α}
    (hMS : M⊆S) (h6 : M.card=6) (h8 : S.card=8) :
    ∃ a b : α, a≠b ∧ a∉M ∧ b∉M ∧ S=insert a (insert b M) := by
  classical
  have hd : (S\M).card=2 := by rw [Finset.card_sdiff_of_subset hMS,h8,h6]
  obtain ⟨a,b,hn,hpair⟩ := Finset.card_eq_two.mp hd
  have ha : a ∈ S\M := by rw [hpair]; simp
  have hb : b ∈ S\M := by rw [hpair]; simp
  obtain ⟨haS,haM⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hbS,hbM⟩ := Finset.mem_sdiff.mp hb
  refine ⟨a,b,hn,haM,hbM,?_⟩
  have hi : insert a (insert b M) ⊆ S := Finset.insert_subset haS (Finset.insert_subset hbS hMS)
  have hc : (insert a (insert b M)).card=8 := by
    rw [Finset.card_insert_of_notMem (by simp [hn,haM]),
      Finset.card_insert_of_notMem hbM,h6]
  exact (Finset.eq_of_subset_of_card_le hi (hc.trans h8.symm).ge).symm

/-- Seven descriptions of the two added edges after a true six matching.
An input is oriented left-to-right. A transposed pair describes the same shape. -/
inductive Kind where
| p4 | p5 | p6 | twoP3 | p3p4 | twoP4 | c4
deriving DecidableEq, Repr

def both (p : Slot × Slot) : Prop := p.1 ≠ none ∧ p.2 ≠ none

/-- These descriptions distinguish components by sharing actual matched indices,
not by counting candidate red edges alone. -/
def TwoDescription (a b : Slot × Slot) : Kind → Prop
| .p4 => a=(none,none) ∨ b=(none,none) ∨
    (∃ i : Fin 6, (a=(none,some i) ∧ b=(some i,none)) ∨
      (b=(none,some i) ∧ a=(some i,none)))
| .p5 => (∃ i j k : Fin 6, i≠j ∧
    ((a=(none,some i) ∧ b=(none,some j)) ∨
     (a=(some i,none) ∧ b=(some j,none)) ∨
     (k≠i ∧
       ((a=(none,some i) ∧ b=(some i,some k)) ∨
        (b=(none,some i) ∧ a=(some i,some k)) ∨
        (a=(some i,none) ∧ b=(some k,some i)) ∨
        (b=(some i,none) ∧ a=(some k,some i))))))
| .p6 => both a ∧ both b ∧ ((a.2=b.1 ∧ a.1≠b.2) ∨ (a.1=b.2 ∧ a.2≠b.1))
| .twoP3 => ∃ i j : Fin 6, i≠j ∧
    ((a=(none,some i) ∧ b=(some j,none)) ∨ (b=(none,some i) ∧ a=(some j,none)))
| .p3p4 => (∃ i j k : Fin 6, i≠j ∧ i≠k ∧
    ((a=(none,some i) ∧ b=(some j,some k)) ∨
     (b=(none,some i) ∧ a=(some j,some k)) ∨
     (a=(some i,none) ∧ b=(some j,some k)) ∨
     (b=(some i,none) ∧ a=(some j,some k))))
| .twoP4 => both a ∧ both b ∧ a.1≠b.2 ∧ a.2≠b.1
| .c4 => both a ∧ both b ∧ a.1=b.2 ∧ a.2=b.1

#print axioms exact_two_extra
end R39EightTwoExtras
namespace R39EightTwoExtras
open R39LowClassification R39MuStraight

theorem seven_exact_two_descriptions (a b : Slot × Slot)
    (hne : a≠b) (ha : a∉matchingSix) (hb : b∉matchingSix)
    (hl : a.1 ≠ none → b.1 ≠ none → a.1≠b.1)
    (hr : a.2 ≠ none → b.2 ≠ none → a.2≠b.2) :
    ∃ k, TwoDescription a b k := by
  rcases a with ⟨x,y⟩
  rcases b with ⟨z,w⟩
  cases x with
  | none =>
    cases y with
    | none => exact ⟨.p4,Or.inl rfl⟩
    | some i =>
      cases z with
      | none =>
        cases w with
        | none => exact ⟨.p4,Or.inr (Or.inl rfl)⟩
        | some j =>
          have hn : i≠j := by rintro rfl; exact hne rfl
          exact ⟨.p5,⟨i,j,i,hn,Or.inl ⟨rfl,rfl⟩⟩⟩
      | some j =>
        cases w with
        | none =>
          by_cases h : i=j
          · subst j; exact ⟨.p4,Or.inr (Or.inr ⟨i,Or.inl ⟨rfl,rfl⟩⟩)⟩
          · exact ⟨.twoP3,⟨i,j,h,Or.inl ⟨rfl,rfl⟩⟩⟩
        | some k =>
          have hik : i≠k := fun h => hr (by simp) (by simp) (congrArg some h)
          by_cases h : i=j
          · subst j
            exact ⟨.p5,⟨i,k,k,hik,Or.inr (Or.inr ⟨hik.symm,Or.inl ⟨rfl,rfl⟩⟩)⟩⟩
          · exact ⟨.p3p4,⟨i,j,k,h,hik,Or.inl ⟨rfl,rfl⟩⟩⟩
  | some i =>
    cases y with
    | none =>
      cases z with
      | none =>
        cases w with
        | none => exact ⟨.p4,Or.inr (Or.inl rfl)⟩
        | some j =>
          by_cases h : j=i
          · subst j; exact ⟨.p4,Or.inr (Or.inr ⟨i,Or.inr ⟨rfl,rfl⟩⟩)⟩
          · exact ⟨.twoP3,⟨j,i,h,Or.inr ⟨rfl,rfl⟩⟩⟩
      | some j =>
        cases w with
        | none =>
          have hn : i≠j := by rintro rfl; exact hne rfl
          exact ⟨.p5,⟨i,j,i,hn,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩⟩
        | some k =>
          have hij : i≠j := fun h => hl (by simp) (by simp) (congrArg some h)
          by_cases h : i=k
          · subst k
            exact ⟨.p5,⟨i,j,j,hij,Or.inr (Or.inr ⟨hij.symm,Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩)⟩⟩
          · exact ⟨.p3p4,⟨i,j,k,hij,h,Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩⟩
    | some j =>
      cases z with
      | none =>
        cases w with
        | none => exact ⟨.p4,Or.inr (Or.inl rfl)⟩
        | some k =>
          have hkj : k≠j := fun h => hr (by simp) (by simp) (congrArg some h.symm)
          by_cases h : k=i
          · subst k
            exact ⟨.p5,⟨i,j,j,hkj,Or.inr (Or.inr ⟨hkj.symm,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩)⟩⟩
          · exact ⟨.p3p4,⟨k,i,j,h,hkj,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩⟩
      | some k =>
        cases w with
        | none =>
          have hki : k≠i := fun h => hl (by simp) (by simp) (congrArg some h.symm)
          by_cases h : k=j
          · subst k
            exact ⟨.p5,⟨j,i,i,hki,Or.inr (Or.inr ⟨hki.symm,Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))⟩)⟩⟩
          · exact ⟨.p3p4,⟨k,i,j,hki,h,Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))⟩⟩
        | some l =>
          have ha' : both (some i,some j) := by simp [both]
          have hb' : both (some k,some l) := by simp [both]
          by_cases h1 : (some i : Slot)=some l <;> by_cases h2 : (some j : Slot)=some k
          · exact ⟨.c4,ha',hb',h1,h2⟩
          · exact ⟨.p6,ha',hb',Or.inr ⟨h1,h2⟩⟩
          · exact ⟨.p6,ha',hb',Or.inl ⟨h2,h1⟩⟩
          · exact ⟨.twoP4,ha',hb',h1,h2⟩

#print axioms seven_exact_two_descriptions
end R39EightTwoExtras
namespace R39EightTwoExtras
open R39LowClassification R39MuStraight

theorem eight_indexed_shape_description (C : Finset (Slot × Slot))
    (hM : matchingSix⊆C) (h8 : C.card=8)
    (hrow : ∀ x : Slot, (C.filter (fun p => p.1=x)).card≤2)
    (hcol : ∀ x : Slot, (C.filter (fun p => p.2=x)).card≤2) :
    ∃ a b k, a≠b ∧ a∉matchingSix ∧ b∉matchingSix ∧
      C=insert a (insert b matchingSix) ∧ TwoDescription a b k := by
  classical
  obtain ⟨a,b,hab,ha,hb,hC⟩ := exact_two_extra hM (by simp [matchingSix]) h8
  have haC : a∈C := by simp [hC]
  have hbC : b∈C := by simp [hC]
  have hl (h : a.1≠none) (_ : b.1≠none) : a.1≠b.1 := by
    intro he
    let c := (a.1,a.1)
    have hcM : c ∈ matchingSix := (mem_matchingSix _ _).mpr ⟨rfl,h⟩
    have hac : a≠c := fun H => ha (H.symm ▸ hcM)
    have hbc : b≠c := fun H => hb (H.symm ▸ hcM)
    have hs : ({a,b,c} : Finset (Slot × Slot)) ⊆ C.filter (fun p => p.1=a.1) := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact Finset.mem_filter.mpr ⟨haC,rfl⟩
      · exact Finset.mem_filter.mpr ⟨hbC,he.symm⟩
      · exact Finset.mem_filter.mpr ⟨hM hcM,rfl⟩
    have hc : ({a,b,c} : Finset (Slot × Slot)).card=3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab,hac]),Finset.card_pair hbc]
    have hd := (Finset.card_le_card hs).trans (hrow a.1)
    omega
  have hr (h : a.2≠none) (_ : b.2≠none) : a.2≠b.2 := by
    intro he
    let c := (a.2,a.2)
    have hcM : c ∈ matchingSix := (mem_matchingSix _ _).mpr ⟨rfl,h⟩
    have hac : a≠c := fun H => ha (H.symm ▸ hcM)
    have hbc : b≠c := fun H => hb (H.symm ▸ hcM)
    have hs : ({a,b,c} : Finset (Slot × Slot)) ⊆ C.filter (fun p => p.2=a.2) := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact Finset.mem_filter.mpr ⟨haC,rfl⟩
      · exact Finset.mem_filter.mpr ⟨hbC,he.symm⟩
      · exact Finset.mem_filter.mpr ⟨hM hcM,rfl⟩
    have hc : ({a,b,c} : Finset (Slot × Slot)).card=3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab,hac]),Finset.card_pair hbc]
    have hd := (Finset.card_le_card hs).trans (hcol a.2)
    omega
  obtain ⟨k,hk⟩ := seven_exact_two_descriptions a b hab ha hb hl hr
  exact ⟨a,b,k,hab,ha,hb,hC,hk⟩

#print axioms eight_indexed_shape_description
end R39EightTwoExtras
