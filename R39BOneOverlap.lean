module
public import R39EightMaster
@[expose] public section


namespace R39BOneOverlap
open R39MuStraight R39LowClassification R39EightTwoExtras
abbrev C := Finset (Slot × Slot)
abbrev col (C : C) (y : Slot) := Finset.univ.filter (fun x => (x,y)∈C)

theorem two_good_extra_columns_share (a b : Slot × Slot) (k : Kind)
    (h : TwoDescription a b k) (hk : k=.p4 ∨ k=.p5 ∨ k=.p6)
    (ha : a.2≠none) (hb : b.2≠none) :
    a.1=b.1 ∨ a.1=b.2 ∨ b.1=a.2 := by
  rcases hk with rfl|rfl|rfl
  · rcases h with rfl|rfl|⟨i,h⟩
    · exact (ha rfl).elim
    · exact (hb rfl).elim
    · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (hb rfl).elim
      · exact (ha rfl).elim
  · obtain ⟨i,j,k,_,h⟩ := h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,h⟩
    · exact Or.inl rfl
    · exact (ha rfl).elim
    · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
      · exact (ha rfl).elim
      · exact (hb rfl).elim
  · rcases h.2.2 with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact Or.inr (Or.inr h1.symm)
    · exact Or.inr (Or.inl h1)

theorem ordered_good_right_slots_share (a b : Slot × Slot) (k : Kind)
    (h : TwoDescription a b k) (hk : k=.p4 ∨ k=.p5 ∨ k=.p6)
    (x y : Slot) (hxy : x≠y)
    (hxa : x=a.2) (hyb : y=b.2)
    (hx : (col (matchingSix∪{a,b}) x).card=2)
    (hy : (col (matchingSix∪{a,b}) y).card=2) :
    ∃ t, (t,x)∈matchingSix∪{a,b} ∧ (t,y)∈matchingSix∪{a,b} := by
  classical
  let S := matchingSix∪{a,b}
  have ha : a.2≠none := by
    intro ha
    have hh : (col S none).card=2 := (hxa.trans ha) ▸ hx
    have hsub : col S none ⊆ {a.1} := by
      intro t ht
      have ht' := (Finset.mem_filter.mp ht).2
      rcases Finset.mem_union.mp ht' with hm|he
      · have he := (mem_matchingSix _ _).mp hm
        exact (he.2 he.1).elim
      · simp only [Finset.mem_insert,Finset.mem_singleton] at he
        rcases he with he|he
        · exact Finset.mem_singleton.mpr (congrArg Prod.fst he)
        · exact (hxy ((hxa.trans ha).trans ((congrArg Prod.snd he).trans hyb.symm))).elim
    have hC := Finset.card_le_card hsub
    simp [hh] at hC
  have hb : b.2≠none := by
    intro hb
    have hh : (col S none).card=2 := (hyb.trans hb) ▸ hy
    have hsub : col S none ⊆ {b.1} := by
      intro t ht
      have ht' := (Finset.mem_filter.mp ht).2
      rcases Finset.mem_union.mp ht' with hm|he
      · have he := (mem_matchingSix _ _).mp hm
        exact (he.2 he.1).elim
      · simp only [Finset.mem_insert,Finset.mem_singleton] at he
        rcases he with he|he
        · exact (hxy ((hxa.trans (congrArg Prod.snd he).symm).trans (hyb.trans hb).symm)).elim
        · exact Finset.mem_singleton.mpr (congrArg Prod.fst he)
    have hC := Finset.card_le_card hsub
    simp [hh] at hC
  have haE : (a.1,x)∈S := by rw [hxa]; exact Finset.mem_union_right _ (by simp)
  have hbE : (b.1,y)∈S := by rw [hyb]; exact Finset.mem_union_right _ (by simp)
  rcases two_good_extra_columns_share a b k h hk ha hb with hh|hh|hh
  · exact ⟨a.1,haE,hh.symm ▸ hbE⟩
  · exact ⟨a.1,haE,Finset.mem_union_left _ ((mem_matchingSix _ _).mpr
      ⟨hh.trans hyb.symm,fun h' => hb (hh.symm.trans h')⟩)⟩
  · exact ⟨b.1,Finset.mem_union_left _ ((mem_matchingSix _ _).mpr
      ⟨hh.trans hxa.symm,fun h' => ha (hh.symm.trans h')⟩),hbE⟩

theorem actual_good_right_slots_share (a b : Slot × Slot) (k : Kind)
    (h : TwoDescription a b k) (hk : k=.p4 ∨ k=.p5 ∨ k=.p6)
    (x y : Slot) (hxy : x≠y)
    (hx : (col (matchingSix∪{a,b}) x).card=2)
    (hy : (col (matchingSix∪{a,b}) y).card=2) :
    ∃ t, (t,x)∈matchingSix∪{a,b} ∧ (t,y)∈matchingSix∪{a,b} := by
  classical
  let S := matchingSix∪{a,b}
  have touches (z : Slot) (hz : (col S z).card=2) : z=a.2 ∨ z=b.2 := by
    by_contra! H
    have hsub : col S z ⊆ {z} := by
      intro t ht
      have ht' := (Finset.mem_filter.mp ht).2
      rcases Finset.mem_union.mp ht' with hm|he
      · exact Finset.mem_singleton.mpr ((mem_matchingSix _ _).mp hm).1
      · simp only [Finset.mem_insert,Finset.mem_singleton] at he
        rcases he with he|he
        · exact (H.1 (congrArg Prod.snd he)).elim
        · exact (H.2 (congrArg Prod.snd he)).elim
    have hC := Finset.card_le_card hsub
    simp [hz] at hC
  rcases touches x hx with hxa|hxb <;> rcases touches y hy with hya|hyb
  · exact (hxy (hxa.trans hya.symm)).elim
  · exact ordered_good_right_slots_share a b k h hk x y hxy hxa hyb hx hy
  · obtain ⟨t,ht,ht'⟩ := ordered_good_right_slots_share a b k h hk y x hxy.symm hya hxb hy hx
    exact ⟨t,ht',ht⟩
  · exact (hxy (hxb.trans hyb.symm)).elim

#print axioms two_good_extra_columns_share
#print axioms actual_good_right_slots_share
end R39BOneOverlap
