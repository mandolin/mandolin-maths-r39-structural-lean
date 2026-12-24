module
public import R39MuConnection
public import R39SmallShapes
@[expose] public section


namespace R39EightCapacities
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

abbrev extRed (W : Finset V) (x : V) := W.filter (fun w => R w x)

theorem two_p3_capacity (W : Finset V) (h p q r s : V)
    (sym : ∀ a b, R a b ↔ R b a) (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (hp : R h p) (hq : R h q)
    (hh : (extRed R W h).card=5)
    (hhr : (extRed R W h ∩ extRed R W r).card≤2)
    (hhs : (extRed R W h ∩ extRed R W s).card≤2)
    (cover : ∀ w∈W, R w p ∨ R w q ∨ R w r ∨ R w s) : False := by
  have hsub : extRed R W h ⊆ (extRed R W h ∩ extRed R W r) ∪
        (extRed R W h ∩ extRed R W s) := by
    intro w hw
    obtain ⟨hW,hw⟩ := Finset.mem_filter.mp hw
    rcases cover w hW with h'|h'|h'|h'
    · exact (tri _ _ _ hw hp ((sym _ _).mp h')).elim
    · exact (tri _ _ _ hw hq ((sym _ _).mp h')).elim
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨hW,hw⟩,Finset.mem_filter.mpr ⟨hW,h'⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨hW,hw⟩,Finset.mem_filter.mpr ⟨hW,h'⟩⟩)
  have H1 := Finset.card_le_card hsub
  have H2 := Finset.card_union_le (extRed R W h ∩ extRed R W r)
    (extRed R W h ∩ extRed R W s)
  omega

theorem two_p4_capacity (W : Finset V) (l r a d b c : V)
    (hW : W.card=20)
    (hl : (extRed R W l).card≤7) (hr : (extRed R W r).card≤7)
    (hinter : (extRed R W l ∩ extRed R W r).Nonempty)
    (ha : (extRed R W a ∩ extRed R W d).card≤3)
    (hb : (extRed R W b ∩ extRed R W c).card≤3)
    (cover : ∀ w∈W, ¬R w l → ¬R w r → (R w a ∧ R w d) ∨ (R w b ∧ R w c)) :
    False := by
  let L := extRed R W l
  let M := extRed R W r
  let D := extRed R W a ∩ extRed R W d
  let E := extRed R W b ∩ extRed R W c
  have hsub : W ⊆ (L∪M)∪(D∪E) := by
    intro w hw
    by_cases hl' : R w l
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw,hl'⟩))
    by_cases hr' : R w r
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw,hr'⟩))
    rcases cover w hw hl' hr' with h|h
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨hw,h.1⟩,Finset.mem_filter.mpr ⟨hw,h.2⟩⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨hw,h.1⟩,Finset.mem_filter.mpr ⟨hw,h.2⟩⟩))
  have hcard := Finset.card_le_card hsub
  have hLM := Finset.card_union_add_card_inter L M
  have hInt : 0 < (L∩M).card := Finset.card_pos.mpr hinter
  have hDE := Finset.card_union_le D E
  have hAll := Finset.card_union_le (L∪M) (D∪E)
  change L.card≤7 at hl
  change M.card≤7 at hr
  change D.card≤3 at ha
  change E.card≤3 at hb
  omega

theorem c4_two_isolate_capacity (W : Finset V) (l r : V)
    (hW : W.card=20)
    (hl : (extRed R W l).card≤7) (hr : (extRed R W r).card≤7)
    (cover : ∀ w∈W, R w l ∨ R w r) : False := by
  exact R39SmallShapes.actual_core_capacity_impossible R W
    ({l,r} : Finset V) (fun _ => 7)
    (by intro w hw; rcases cover w hw with h|h <;> first | exact ⟨l,by simp,h⟩ | exact ⟨r,by simp,h⟩)
    (by intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx;
        rcases hx with rfl|rfl; exact hl; exact hr)
    hW (by by_cases h : l=r <;> simp [h,Finset.sum_insert])

#print axioms two_p3_capacity
#print axioms two_p4_capacity
#print axioms c4_two_isolate_capacity
end R39EightCapacities
