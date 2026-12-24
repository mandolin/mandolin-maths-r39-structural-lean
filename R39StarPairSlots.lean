module
public import R39StarSlot
@[expose] public section


namespace R39StarSlot
open R39LowClassification R39EightTwoExtras R39MuStraight

theorem p4_adjacent_double (a b : Slot × Slot)
    (ha : a∉matchingSix) (hb : b∉matchingSix)
    (h : TwoDescription a b .p4)
    (hL : ∃ y, (none,y)∈M a b) (hR : ∃ x, (x,none)∈M a b)
    (i j z : Slot) (hij : i≠j)
    (hi : (i,z)∈M a b) (hj : (j,z)∈M a b) :
    ∃ d x, (d=i ∨ d=j) ∧ x≠z ∧ (d,x)∈M a b ∧
      ∀ e y, e≠d → (e,z)∈M a b → (e,y)∈M a b → y=z := by
  have core (a b : Slot × Slot) (ha : a∉matchingSix) (hb : b∉matchingSix)
      (h : a=(none,none) ∨ ∃ t : Fin 6, a=(none,some t) ∧ b=(some t,none))
      (hi : (i,z)∈M a b) (hj : (j,z)∈M a b) :
      ∃ d x, (d=i ∨ d=j) ∧ x≠z ∧ (d,x)∈M a b ∧
        ∀ e y, e≠d → (e,z)∈M a b → (e,y)∈M a b → y=z := by
    rcases h with rfl | ⟨t,rfl,rfl⟩
    · obtain ⟨u,v⟩ := b
      have HB : ¬(u=v ∧ u≠none) := fun hh => hb ((mem_matchingSix u v).mpr hh)
      simp only [M,Finset.mem_union,mem_matchingSix,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hi hj ⊢
      by_cases hv : v=none
      · subst v
        have hu : u≠none := by
          intro hn
          subst u
          exact hij (by grind)
        have hz : z=none := by grind
        subst z
        refine ⟨u,u,by grind,hu,Or.inl ⟨rfl,hu⟩,?_⟩
        grind
      · have hu : u≠v := fun h => HB ⟨h,fun hn => hv (h.symm.trans hn)⟩
        have hz : z=v := by grind
        subst z
        refine ⟨u,u,by grind,hu,?_,?_⟩
        · by_cases hun : u=none
          · exact Or.inr (Or.inl ⟨hun,hun⟩)
          · exact Or.inl ⟨rfl,hun⟩
        · grind
    · simp only [M,Finset.mem_union,mem_matchingSix,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hi hj ⊢
      have hz : z=some t := by grind
      subst z
      refine ⟨some t,none,by grind,by simp,Or.inr (Or.inr ⟨rfl,rfl⟩),?_⟩
      grind
  have hswap : M a b=M b a := by simp [M, Finset.pair_comm]
  rcases h with h|h|⟨t,h|h⟩
  · exact core a b ha hb (Or.inl h) hi hj
  · rw [hswap] at hi hj ⊢
    exact core b a hb ha (Or.inl h) hi hj
  · exact core a b ha hb (Or.inr ⟨t,h⟩) hi hj
  · rw [hswap] at hi hj ⊢
    exact core b a hb ha (Or.inr ⟨t,h⟩) hi hj

#print axioms p4_adjacent_double
end R39StarSlot
