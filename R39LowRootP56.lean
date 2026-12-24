module
public import R39SelectedRoot
@[expose] public section


namespace R39SelectedRoot
open R39RootActual R39RootBudget R39CrossActual R39Skeleton R39StarTop R39LowRootActual
open R39LowClassification R39EightTwoExtras R39MuNames R39MuStraight R39StarSlot
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem counted_right_isolate (r : V) (p : RootRed R r)
    (q : RootBlack R r) (hq : q∈privateColumns R r p) (hq1 : actualLabel R r q=1) :
    Isolate R r p.val := by
  refine Or.inr ⟨q.val,?_ ,?_⟩
  · exact Finset.mem_erase.mpr ⟨q.property.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hq).2⟩⟩
  · intro x hx hE
    have H := actual_skeleton_col_degree R r p q hq
    rw [hq1] at H
    have hx' := Finset.mem_erase.mp hx
    have hum : x∈(redTargets R r q).erase p.val := by
      refine Finset.mem_erase.mpr ⟨hx'.1,Finset.mem_filter.mpr ⟨?_,hE⟩⟩
      simpa [rootRed] using (Finset.mem_filter.mp hx'.2).2
    have C := Finset.card_pos.mpr ⟨x,hum⟩
    omega

def ActualKind (u v : V) (k : Kind) : Prop :=
  ∃ E : Vert ↪ V,
    (∀ y, y∈side R u v ↔ ∃ i, E (i,false)=y) ∧
    (∀ y, y∈side R v u ↔ ∃ i, E (i,true)=y) ∧
    ∃ a b, a≠b ∧ a∉matchingSix ∧ b∉matchingSix ∧ TwoDescription a b k ∧
      ∀ x y, R (E x) (E y) ↔ Adj (M a b) x y

theorem actual_low_root_to_p56 (r : V)
    (h36 : Fintype.card V=36)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : HasRedPair R 9)
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (hcap : ∀ x y, x≠y → ¬R x y → (Finset.univ.filter (fun z => R x z ∧ R y z)).card≤3)
    (hr : ∀ q : RootBlack R r, actualLabel R r q=1 ∨ actualLabel R r q=2 ∨ actualLabel R r q=3)
    (allhr : ∀ a (z : RootBlack R a), actualLabel R a z≤3)
    (low : layerCard (actualLabel R r) 1=2 ∨ layerCard (actualLabel R r) 1=3)
    (rows : ∀ x, layerEdges (inside R r) (actualLabel R r) 1 x+actualLabel R r x ≤
      layerEdges (inside R r) (actualLabel R r) 3 x+2) :
    ∃ p : RootRed R r, actualSkeleton R r p=8 ∧
      (ActualKind R r p.val .p5 ∨ ActualKind R r p.val .p6) := by
  have H : ∃ p : RootRed R r, actualSkeleton R r p=8 ∧ Isolate R r p.val := by
    rcases low with h2|h3
    · obtain ⟨p,hp,q,hq,hq1⟩ := actual_two R r h36 sym irr tri h9 h8 hcap hr allhr h2 rows
      exact ⟨p,hp,counted_right_isolate R r p q hq hq1⟩
    · exact R39FiveShapes.actual_three_selects R r h36 sym irr tri h9 h8 hcap hr allhr h3 rows
  obtain ⟨p,hp,hi⟩ := H
  have hm := hp
  rw [R39MuConnection.actualSkeleton_eq_cross R r p tri] at hm
  obtain ⟨E,hA,hB,a,b,k,hab,ha,hb,hd,hh,he⟩ :=
    selected_actual_shape R r p.val h36 p.property sym irr tri h9 h8 hcap hm hi
  refine ⟨p,hp,?_⟩
  rcases hh with rfl|rfl
  · exact Or.inl ⟨E,hA,hB,a,b,hab,ha,hb,hd,he⟩
  · exact Or.inr ⟨E,hA,hB,a,b,hab,ha,hb,hd,he⟩

theorem actual_four_from_p56_exclusions (r : V)
    (h36 : Fintype.card V=36)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : HasRedPair R 9)
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (hcap : ∀ x y, x≠y → ¬R x y → (Finset.univ.filter (fun z => R x z ∧ R y z)).card≤3)
    (hr : ∀ q : RootBlack R r, actualLabel R r q=1 ∨ actualLabel R r q=2 ∨ actualLabel R r q=3)
    (allhr : ∀ a (z : RootBlack R a), actualLabel R a z≤3)
    (rows : ∀ x, layerEdges (inside R r) (actualLabel R r) 1 x+actualLabel R r x ≤
      layerEdges (inside R r) (actualLabel R r) 3 x+2)
    (no5 : ∀ p : RootRed R r, ¬ ActualKind R r p.val .p5)
    (no6 : layerCard (actualLabel R r) 1≤3 → ∀ p : RootRed R r, ¬ ActualKind R r p.val .p6) :
    layerCard (actualLabel R r) 1=4 := by
  rcases R39BOneActual.actual_b1_in_two_three_four R r sym irr tri h8 h36 h9 hcap hr rows with h2|h3|h4
  · have H := actual_low_root_to_p56 R r h36 sym irr tri h9 h8 hcap hr allhr (Or.inl h2) rows
    obtain ⟨p,_,h|h⟩ := H
    · exact (no5 p h).elim
    · exact (no6 (by omega) p h).elim
  · have H := actual_low_root_to_p56 R r h36 sym irr tri h9 h8 hcap hr allhr (Or.inr h3) rows
    obtain ⟨p,_,h|h⟩ := H
    · exact (no5 p h).elim
    · exact (no6 (by omega) p h).elim
  · exact h4

#print axioms actual_low_root_to_p56
#print axioms actual_four_from_p56_exclusions
end R39SelectedRoot
