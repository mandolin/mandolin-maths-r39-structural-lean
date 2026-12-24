module
public import R39P6QOneTwo
public import R39LayerThree
@[expose] public section


open scoped BigOperators
namespace R39SelectedRoot
open R39P56Root R39P56RootEntry R39RootBudget R39RootActual R39CrossActual R39Skeleton R39LayerThree
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_retained_equals_resid (u : V) (z : RootBlack R u)
    (sym : ∀ x y, R x y ↔ R y x) :
    retainedRedEdgeCount (inside R u) z=edgeCount R (resid R u z.val) := by
  classical
  let S : Finset (RootBlack R u) := Finset.univ.filter (fun x => x≠z ∧ ¬inside R u x z)
  let em : RootBlack R u ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have hS : S.map em=resid R u z.val := by
    ext x
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp h
      obtain ⟨hne,hn⟩ := (Finset.mem_filter.mp ha).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,a.property.1,fun e => hne (Subtype.ext e),
        fun h => a.property.2 ((sym _ _).mp h),fun h => hn ((sym _ _).mp h)⟩
    · intro h
      obtain ⟨hu,hz,hNu,hNz⟩ := (Finset.mem_filter.mp h).2
      refine Finset.mem_map.mpr ⟨⟨x,hu,fun h => hNu ((sym _ _).mp h)⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩,rfl⟩
      · exact fun h => hz (congrArg Subtype.val h)
      · exact fun h => hNz ((sym _ _).mp h)
  rw [←hS]
  unfold edgeCount
  simp only [Finset.sum_map]
  unfold retainedRedEdgeCount
  simp only [S,Finset.sum_filter]
  trans (∑ a : RootBlack R u, ∑ b : RootBlack R u,
    if a≠z ∧ ¬inside R u a z then
      if b≠z ∧ ¬inside R u b z then if a.val<b.val ∧ R a.val b.val then 1 else 0
      else 0 else 0)
  · apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases h₁ : a≠z ∧ ¬inside R u a z <;> by_cases h₂ : b≠z ∧ ¬inside R u b z <;>
      simp [h₁,h₂,inside,Subtype.coe_lt_coe]
  · apply Finset.sum_congr rfl
    intro a _
    by_cases h₁ : a≠z ∧ ¬inside R u a z <;> simp [h₁,em]

theorem actual_margin_z (u : V) (z : RootBlack R u)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h36 : Fintype.card V=36)
    (reg : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card=8)
    (hr : ∀ q : RootBlack R u, actualLabel R u q=1 ∨ actualLabel R u q=2 ∨ actualLabel R u q=3)
    (hz : actualLabel R u z=1) :
    let m := edgeCount R (resid R u z.val)
    let d1 := layerEdges (inside R u) (actualLabel R u) 1 z
    let d3 := layerEdges (inside R u) (actualLabel R u) 3 z
    m+d1=38+d3 ∧ (m : ℤ)=37+eps (inside R u) (actualLabel R u) z := by
  let E := inside R u
  let l := actualLabel R u
  have s (a b : RootBlack R u) : E a b ↔ E b a := sym _ _
  have h27 := actual_root_black_card R u h36 (irr u) (reg u)
  have h56 := actual_root_label_total R u sym irr tri reg
  have hd := actual_degree_add_label R u sym reg
  have casesZ := actual_row_layer_partition E l hr z
  have census := actual_undirected_deletion_from_labels E l z s (fun a => irr a.val)
    (fun a b hab haz hbz => tri _ _ _ hab hbz ((sym _ _).mp haz)) hr hd h27 h56
  rw [show retainedRedEdgeCount E z=edgeCount R (resid R u z.val) from actual_retained_equals_resid R u z sym] at census
  have d := hd z
  change (Finset.univ.filter (fun y => E y z)).card + l z = 8 at d
  change l z=1 at hz
  change edgeCount R (resid R u z.val)+layerEdges E l 1 z=38+layerEdges E l 3 z ∧
    (edgeCount R (resid R u z.val) : ℤ)=37+eps E l z
  unfold eps
  omega

#print axioms actual_retained_equals_resid
#print axioms actual_margin_z
end R39SelectedRoot
