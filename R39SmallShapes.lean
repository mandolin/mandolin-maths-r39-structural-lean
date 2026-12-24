module
public import R39MatchingActual
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section


namespace R39SmallShapes
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_independent_core_hit
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i ≠ j ∧ R (f i) (f j))
    (m : ℕ) (e : Fin m × Bool ↪ V) (S : Finset V) (w : V)
    (hc : S.card + m = 8) (hws : w ∉ S)
    (hwe : ∀ i b, w ≠ e (i,b))
    (hS : ∀ a∈S, ∀ b∈S, ¬R a b)
    (hDisj : ∀ i b, e (i,b) ∉ S)
    (hOff : ∀ i j b c, i ≠ j → ¬R (e (i,b)) (e (j,c)))
    (hEdge : ∀ i, R (e (i,false)) (e (i,true)))
    (hCross : ∀ a∈S, ∀ i b, ¬R a (e (i,b))) :
    ∃ a∈S, R w a := by
  classical
  by_contra hbad
  have hwS (a : V) (ha : a∈S) : ¬R w a := fun h => hbad ⟨a,ha,h⟩
  let f (i : Fin m) := if R w (e (i,false)) then true else false
  have hwE (i : Fin m) : ¬R w (e (i,f i)) := by
    by_cases h : R w (e (i,false))
    · have h' := tri _ _ _ h (hEdge i)
      simpa [f,h,sym (e (i,true)) w] using h'
    · simpa [f,h]
  let T := Finset.univ.map
    (⟨fun i => e (i,f i), fun _ _ h => congrArg Prod.fst (e.injective h)⟩ :
      Fin m ↪ V)
  have hT (x : V) (hx : x∈T) : ∃ i, e (i,f i)=x := by
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hx
    exact ⟨i,hi⟩
  let U := insert w (S∪T)
  have hst : Disjoint S T := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨i,rfl⟩ := hT x hx'
    exact hDisj i _ hx
  have hwn : w∉S∪T := by
    intro h
    rcases Finset.mem_union.mp h with h|h
    · exact hws h
    · obtain ⟨i,hi⟩ := hT w h
      exact hwe i _ hi.symm
  have htc : T.card=m := by simp [T]
  have huc : U.card=9 := by simp [U,hwn,Finset.card_union_of_disjoint hst,htc,hc]
  have Hcard : Fintype.card (Fin 9) ≤ Fintype.card {x : V // x∈U} := by simp [huc]
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le Hcard
  obtain ⟨i,j,_,hr⟩ := h9 (g.trans ⟨Subtype.val,Subtype.val_injective⟩)
  have hi := (g i).property
  have hj := (g j).property
  have indep (a b : V) (ha : a∈U) (hb : b∈U) : ¬R a b := by
    simp only [U,Finset.mem_insert,Finset.mem_union] at ha hb
    rcases ha with rfl|ha|ha <;> rcases hb with rfl|hb|hb
    · exact irr _
    · exact hwS _ hb
    · obtain ⟨k,rfl⟩ := hT _ hb; exact hwE k
    · exact fun h => hwS _ ha ((sym _ _).mp h)
    · exact hS _ ha _ hb
    · obtain ⟨k,rfl⟩ := hT _ hb; exact hCross _ ha k _
    · obtain ⟨k,rfl⟩ := hT _ ha; exact fun h => hwE k ((sym _ _).mp h)
    · obtain ⟨k,rfl⟩ := hT _ ha; exact fun h => hCross _ hb k _ ((sym _ _).mp h)
    · obtain ⟨k,rfl⟩ := hT _ ha
      obtain ⟨l,rfl⟩ := hT _ hb
      by_cases h : k=l
      · subst l; exact irr _
      · exact hOff k l _ _ h
  exact indep _ _ hi hj hr

#print axioms actual_independent_core_hit
end R39SmallShapes
namespace R39SmallShapes
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (R : V → V → Prop) [DecidableRel R]

/-- A choice core of two isolates or of two path leaves and an isolate
cannot hit all twenty outside vertices at the indicated external capacities. -/
theorem actual_core_capacity_impossible (W S : Finset V) (cap : V → ℕ)
    (cover : ∀ w∈W, ∃ a∈S, R w a)
    (hcap : ∀ a∈S, (W.filter (fun w => R w a)).card ≤ cap a)
    (h20 : W.card=20) (hs : (∑ a ∈ S, cap a)<20) : False := by
  classical
  let N (a : V) := W.filter (fun w => R w a)
  have hsub : W ⊆ S.biUnion N := by
    intro w hw
    obtain ⟨a,ha,H⟩ := cover w hw
    exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_filter.mpr ⟨hw,H⟩⟩
  have h := (Finset.card_le_card hsub).trans
    ((Finset.card_biUnion_le (s := S) (t := N)).trans (Finset.sum_le_sum hcap))
  omega

theorem path_four_hits_both_leaves {a b c d : Prop} (hab : a → ¬b)
    (hcd : c → ¬d) (hac : a ∨ c) (had : a ∨ d) (hbd : b ∨ d) : a ∧ d := by
  by_cases ha : a
  · exact ⟨ha,hbd.resolve_left (hab ha)⟩
  · exact False.elim ((hcd (hac.resolve_left ha)) (had.resolve_left ha))

theorem actual_path_four_capacity_impossible (W : Finset V) (l r a d : V)
    (h20 : W.card=20)
    (hl : (W.filter (fun w => R w l)).card ≤ 7)
    (hr : (W.filter (fun w => R w r)).card ≤ 7)
    (had : (W.filter (fun w => R w a ∧ R w d)).card ≤ 3)
    (cover : ∀ w∈W, ¬R w l → ¬R w r → R w a ∧ R w d) : False := by
  classical
  let L := W.filter (fun w => R w l)
  let E := W.filter (fun w => R w r)
  let D := W.filter (fun w => R w a ∧ R w d)
  have hsub : W ⊆ (L∪E)∪D := by
    intro w hw
    by_cases hwl : R w l
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw,hwl⟩))
    by_cases hwr : R w r
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw,hwr⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw,cover w hw hwl hwr⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (L∪E) D
  have h3 := Finset.card_union_le L E
  change L.card≤7 at hl
  change E.card≤7 at hr
  change D.card≤3 at had
  omega

#print axioms actual_core_capacity_impossible
#print axioms path_four_hits_both_leaves
#print axioms actual_path_four_capacity_impossible
end R39SmallShapes
namespace R39SmallShapes
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_core_shape_no
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i ≠ j ∧ R (f i) (f j))
    (m : ℕ) (e : Fin m × Bool ↪ V) (S W : Finset V) (cap : V → ℕ)
    (hc : S.card + m = 8) (hws : Disjoint W S)
    (hwe : ∀ w∈W, ∀ i b, w ≠ e (i,b))
    (hS : ∀ a∈S, ∀ b∈S, ¬R a b)
    (hDisj : ∀ i b, e (i,b) ∉ S)
    (hOff : ∀ i j b c, i ≠ j → ¬R (e (i,b)) (e (j,c)))
    (hEdge : ∀ i, R (e (i,false)) (e (i,true)))
    (hCross : ∀ a∈S, ∀ i b, ¬R a (e (i,b)))
    (hcap : ∀ a∈S, (W.filter (fun w => R w a)).card ≤ cap a)
    (h20 : W.card=20) (hs : (∑ a ∈ S, cap a)<20) : False := by
  apply actual_core_capacity_impossible R W S cap _ hcap h20 hs
  intro w hw
  exact actual_independent_core_hit R sym irr tri h9 m e S w hc
    (fun h => Finset.disjoint_left.mp hws hw h) (hwe w hw) hS hDisj hOff hEdge hCross

theorem actual_path_four_with_four_matches_no
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i ≠ j ∧ R (f i) (f j))
    (e : Fin 4 × Bool ↪ V) (W : Finset V) (l r a b c d : V)
    (hAB : R a b) (hCD : R c d)
    (hOff : ∀ i j B C, i ≠ j → ¬R (e (i,B)) (e (j,C)))
    (hEdge : ∀ i, R (e (i,false)) (e (i,true)))
    (hwe : ∀ w∈W, ∀ i B, w ≠ e (i,B))
    (hCores : ∀ (S : Finset V), (S={l,r,a,c} ∨ S={l,r,a,d} ∨ S={l,r,b,d}) →
      S.card=4 ∧ Disjoint W S ∧ (∀ p∈S, ∀ q∈S, ¬R p q) ∧
      (∀ i B, e (i,B)∉S) ∧ (∀ x∈S, ∀ i B, ¬R x (e (i,B))))
    (h20 : W.card=20)
    (hl : (W.filter (fun w => R w l)).card ≤ 7)
    (hr : (W.filter (fun w => R w r)).card ≤ 7)
    (had : (W.filter (fun w => R w a ∧ R w d)).card ≤ 3) : False := by
  apply actual_path_four_capacity_impossible R W l r a d h20 hl hr had
  intro w hw hwl hwr
  have hit (S : Finset V) (hS : S={l,r,a,c} ∨ S={l,r,a,d} ∨ S={l,r,b,d}) :
      ∃ y∈S, R w y := by
    obtain ⟨hcard,hd,hi,he,hx⟩ := hCores S hS
    exact actual_independent_core_hit R sym irr tri h9 4 e S w (by omega)
      (fun h => Finset.disjoint_left.mp hd hw h) (hwe w hw) hi he hOff hEdge hx
  have H (x y : V) (hp : ∃ z∈({l,r,x,y} : Finset V), R w z) : R w x ∨ R w y := by
    obtain ⟨z,hz,h⟩ := hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact (hwl h).elim
    · exact (hwr h).elim
    · exact Or.inl h
    · exact Or.inr h
  exact path_four_hits_both_leaves
    (fun h h' => tri _ _ _ h hAB ((sym _ _).mp h'))
    (fun h h' => tri _ _ _ h hCD ((sym _ _).mp h'))
    (H a c (hit _ (Or.inl rfl)))
    (H a d (hit _ (Or.inr (Or.inl rfl))))
    (H b d (hit _ (Or.inr (Or.inr rfl))))

#print axioms actual_core_shape_no
#print axioms actual_path_four_with_four_matches_no
end R39SmallShapes
