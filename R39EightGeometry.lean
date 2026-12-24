module
public import R39EightOverlap
@[expose] public section


namespace R39EightGeometry
open R39EightCapacities
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

/-- If an external vertex does not hit both leaves, at least one true
independent pair of this P4 is entirely black to it. -/
theorem path_four_black_pair (w a b c d : V)
    (sym : ∀ a b, R a b ↔ R b a) (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (hab : R a b) (hcd : R c d) (hnot : ¬(R w a ∧ R w d)) :
    (¬R w a ∧ ¬R w c) ∨ (¬R w a ∧ ¬R w d) ∨ (¬R w b ∧ ¬R w d) := by
  by_contra h
  have h1 : R w a ∨ R w c := by
    by_contra! hn
    exact h (Or.inl hn)
  have h2 : R w a ∨ R w d := by
    by_contra! hn
    exact h (Or.inr (Or.inl hn))
  have h3 : R w b ∨ R w d := by
    by_contra! hn
    exact h (Or.inr (Or.inr hn))
  exact hnot (R39SmallShapes.path_four_hits_both_leaves
    (fun ha hb => tri _ _ _ ha hab ((sym _ _).mp hb))
    (fun hc hd => tri _ _ _ hc hcd ((sym _ _).mp hd)) h1 h2 h3)

theorem cycle_four_black_side (w a b c d : V)
    (sym : ∀ a b, R a b ↔ R b a) (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (hab : R a b) (hbc : R b c) (hcd : R c d) (hda : R d a) :
    (¬R w a ∧ ¬R w c) ∨ (¬R w b ∧ ¬R w d) := by
  by_cases ha : R w a
  · exact Or.inr ⟨fun hb => tri _ _ _ ha hab ((sym _ _).mp hb),
      fun hd => tri _ _ _ hd hda ((sym _ _).mp ha)⟩
  by_cases hc : R w c
  · exact Or.inr ⟨fun hb => tri _ _ _ hb hbc ((sym _ _).mp hc),
      fun hd => tri _ _ _ hc hcd ((sym _ _).mp hd)⟩
  exact Or.inl ⟨ha,hc⟩

/-- This transports eight-core forcing to the actual disjoint block names.
The input only asserts which candidate cores are genuine independent sets,
not that any external vertex hits them. -/
theorem covered_core (m : ℕ) (e : Fin m × Bool ↪ V)
    (S W : Finset V)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (hc : S.card + m=8) (hws : Disjoint W S)
    (hwe : ∀ w∈W, ∀ i b, w≠e (i,b))
    (hS : ∀ a∈S, ∀ b∈S, ¬R a b)
    (hDisj : ∀ i b, e (i,b)∉S)
    (hOff : ∀ i j b c, i≠j → ¬R (e (i,b)) (e (j,c)))
    (hEdge : ∀ i, R (e (i,false)) (e (i,true)))
    (hCross : ∀ a∈S, ∀ i b, ¬R a (e (i,b))) :
    ∀ w∈W, ∃ a∈S, R w a := by
  intro w hw
  exact R39SmallShapes.actual_independent_core_hit R sym irr tri h9 m e S w hc
    (fun h => Finset.disjoint_left.mp hws hw h) (hwe w hw) hS hDisj hOff hEdge hCross

#print axioms path_four_black_pair
#print axioms cycle_four_black_side
#print axioms covered_core
end R39EightGeometry
namespace R39EightGeometry
open R39EightCapacities
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

/-- Two actual P4 components: every black-to-isolates external point hits
both leaves on at least one path. The forcing premise is a true core
extension derived by covered_core, not an asserted numerical bound. -/
theorem actual_two_p4_path_cover
    (W : Finset V) (l r a b c d e f g h : V)
    (sym : ∀ a b, R a b ↔ R b a) (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (hab : R a b) (hcd : R c d) (hef : R e f) (hgh : R g h)
    (force : ∀ x y z t : V,
      ((x=a ∧ y=c) ∨ (x=a ∧ y=d) ∨ (x=b ∧ y=d)) →
      ((z=e ∧ t=g) ∨ (z=e ∧ t=h) ∨ (z=f ∧ t=h)) →
      ∀ w∈W, ∃ i∈({l,r,x,y,z,t} : Finset V), R w i)
    (w : V) (hw : w∈W) (hl : ¬R w l) (hr : ¬R w r) :
    (R w a ∧ R w d) ∨ (R w e ∧ R w h) := by
  by_contra! H
  have hleft := path_four_black_pair R w a b c d sym tri hab hcd (fun h => H.1 h.1 h.2)
  have hright := path_four_black_pair R w e f g h sym tri hef hgh (fun h => H.2 h.1 h.2)
  have left : ∃ x y, ((x=a ∧ y=c) ∨ (x=a ∧ y=d) ∨ (x=b ∧ y=d)) ∧
      ¬R w x ∧ ¬R w y := by
    rcases hleft with h|h|h
    · exact ⟨a,c,Or.inl ⟨rfl,rfl⟩,h⟩
    · exact ⟨a,d,Or.inr (Or.inl ⟨rfl,rfl⟩),h⟩
    · exact ⟨b,d,Or.inr (Or.inr ⟨rfl,rfl⟩),h⟩
  have right : ∃ z t, ((z=e ∧ t=g) ∨ (z=e ∧ t=h) ∨ (z=f ∧ t=h)) ∧
      ¬R w z ∧ ¬R w t := by
    rcases hright with hp|hp|hp
    · exact ⟨e,g,Or.inl ⟨rfl,rfl⟩,hp⟩
    · exact ⟨e,h,Or.inr (Or.inl ⟨rfl,rfl⟩),hp⟩
    · exact ⟨f,h,Or.inr (Or.inr ⟨rfl,rfl⟩),hp⟩
  obtain ⟨x,y,hxy,hx,hy⟩ := left
  obtain ⟨z,t,hzt,hz,ht⟩ := right
  obtain ⟨k,hk,hred⟩ := force x y z t hxy hzt w hw
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl
  · exact hl hred
  · exact hr hred
  · exact hx hred
  · exact hy hred
  · exact hz hred
  · exact ht hred

theorem actual_c4_isolate_cover
    (W : Finset V) (l r a b c d : V)
    (sym : ∀ a b, R a b ↔ R b a) (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (hab : R a b) (hbc : R b c) (hcd : R c d) (hda : R d a)
    (force1 : ∀ w∈W, ∃ i∈({l,r,a,c} : Finset V), R w i)
    (force2 : ∀ w∈W, ∃ i∈({l,r,b,d} : Finset V), R w i)
    (w : V) (hw : w∈W) : R w l ∨ R w r := by
  by_contra! H
  rcases cycle_four_black_side R w a b c d sym tri hab hbc hcd hda with h|h
  · obtain ⟨i,hi,hred⟩ := force1 w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact H.1 hred
    · exact H.2 hred
    · exact h.1 hred
    · exact h.2 hred
  · obtain ⟨i,hi,hred⟩ := force2 w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact H.1 hred
    · exact H.2 hred
    · exact h.1 hred
    · exact h.2 hred

#print axioms actual_two_p4_path_cover
#print axioms actual_c4_isolate_cover
end R39EightGeometry
