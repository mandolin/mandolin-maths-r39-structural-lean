module
public import R39LowRootActual
@[expose] public section


namespace R39StarSlot
open R39LowClassification R39EightTwoExtras R39MuStraight
abbrev M (a b : Slot × Slot) := matchingSix ∪ {a,b}

theorem p4_from_no_isolates (a b : Slot × Slot) (k : Kind)
    (ha : a∉matchingSix) (hb : b∉matchingSix)
    (h : TwoDescription a b k) (hk : k=.p4 ∨ k=.p5 ∨ k=.p6)
    (hL : ∃ y, (none,y)∈M a b) (hR : ∃ x, (x,none)∈M a b) :
    k=.p4 := by
  have hl : a.1=none ∨ b.1=none := by
    obtain ⟨y,hy⟩ := hL
    simp only [M,Finset.mem_union,mem_matchingSix,Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with ⟨_,hi⟩|ha|hb
    · exact (hi rfl).elim
    · exact Or.inl (congrArg Prod.fst ha).symm
    · exact Or.inr (congrArg Prod.fst hb).symm
  have hr : a.2=none ∨ b.2=none := by
    obtain ⟨x,hx⟩ := hR
    simp only [M,Finset.mem_union,mem_matchingSix,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with ⟨hi,hn⟩|ha|hb
    · exact (hn hi).elim
    · exact Or.inl (congrArg Prod.snd ha).symm
    · exact Or.inr (congrArg Prod.snd hb).symm
  rcases hk with rfl|rfl|rfl
  · rfl
  · rcases h with ⟨i,j,k,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩⟩ <;> simp at hl hr
  · exact False.elim (hl.elim h.1.1 h.2.1.1)
end R39StarSlot
#print axioms R39StarSlot.p4_from_no_isolates
