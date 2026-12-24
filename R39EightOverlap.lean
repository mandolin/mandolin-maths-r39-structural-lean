module
public import R39EightCapacities
@[expose] public section


namespace R39EightOverlap
open R39EightCapacities
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem shared_root_outside_overlap_two (W : Finset V) (root x y : V)
    (sym : ∀ a b, R a b ↔ R b a) (hr : root∉W)
    (hxr : R x root) (hyr : R y root)
    (hxy : x≠y) (hblack : ¬R x y)
    (hcap : ∀ a b, a≠b → ¬R a b →
      (Finset.univ.filter (fun z => R a z ∧ R b z)).card≤3) :
    (extRed R W x ∩ extRed R W y).card≤2 := by
  classical
  let D := extRed R W x ∩ extRed R W y
  have hn : root∉D := fun h => hr (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).1
  have hd : insert root D ⊆ Finset.univ.filter (fun z => R x z ∧ R y z) := by
    intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_insert.mp hz with rfl|h
    · exact ⟨hxr,hyr⟩
    · exact ⟨(sym _ _).mp (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2,
        (sym _ _).mp (Finset.mem_filter.mp (Finset.mem_inter.mp h).2).2⟩
  have h := (Finset.card_le_card hd).trans (hcap x y hxy hblack)
  rw [Finset.card_insert_of_notMem hn] at h
  change D.card≤2
  omega

theorem actual_isolates_overlap (A B W : Finset V) (u v l r : V)
    (sym : ∀ a b, R a b ↔ R b a)
    (partition : ∀ x, x=u ∨ x=v ∨ x∈A ∨ x∈B ∨ x∈W)
    (hlv : ¬R l v) (hru : ¬R r u)
    (hl : ∀ x∈B, ¬R l x) (hr : ∀ x∈A, ¬R r x)
    (hlr : l≠r) (hblack : ¬R l r)
    (hpositive : ∀ a b, a≠b → ¬R a b → ∃ z, R a z ∧ R b z) :
    (extRed R W l ∩ extRed R W r).Nonempty := by
  obtain ⟨z,hlz,hrz⟩ := hpositive l r hlr hblack
  have hw : z∈W := by
    rcases partition z with rfl|rfl|ha|hb|hw
    · exact (hru hrz).elim
    · exact (hlv hlz).elim
    · exact (hr _ ha hrz).elim
    · exact (hl _ hb hlz).elim
    · exact hw
  exact ⟨z,Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hw,(sym _ _).mp hlz⟩,
    Finset.mem_filter.mpr ⟨hw,(sym _ _).mp hrz⟩⟩⟩

/-- The shorter P3+P4 rejection uses only the star center's own external neighbors. -/
theorem actual_p3p4_short_capacity (W : Finset V) (h p q t r s : V)
    (sym : ∀ a b, R a b ↔ R b a) (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (hp : R h p) (hq : R h q)
    (hh : (extRed R W h).card=5)
    (hht : (extRed R W h ∩ extRed R W t).card≤2)
    (hhs : (extRed R W h ∩ extRed R W s).card≤2)
    (cover : ∀ w∈W, R w p ∨ R w q ∨ R w t ∨ (R w r ∧ R w s)) : False := by
  apply two_p3_capacity R W h p q t s sym tri hp hq hh hht hhs
  intro w hw
  rcases cover w hw with h|h|h|⟨_,h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

#print axioms shared_root_outside_overlap_two
#print axioms actual_isolates_overlap
#print axioms actual_p3p4_short_capacity
end R39EightOverlap
