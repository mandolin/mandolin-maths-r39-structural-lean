module
public import R39ActualCommonBlack
public import R39Label56Subtype
public import R39Slack0600
@[expose] public section


namespace R39CrossActual
open scoped BigOperators
open R39RootActual
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]
abbrev RootBlack (r : V) := {z : V // IsBlackFrom R r z}
def rootRed (r : V) : Finset V := Finset.univ.filter (R r)
abbrev inside (r : V) (x y : RootBlack R r) : Prop := R x.val y.val
def actualLabel (r : V) (x : RootBlack R r) : ℕ :=
  ((rootRed R r).filter (fun p => R p x.val)).card

theorem actual_root_label_total (r : V)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬ R a a)
    (tri : ∀ a b c, R a b → R b c → ¬ R c a)
    (reg : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card=8) :
    (∑ x : RootBlack R r, actualLabel R r x)=56 := by
  let F := Finset.univ.filter (fun x : V => x≠r ∧ ¬ R r x)
  have H : ∀ x : V, x∈F ↔ IsBlackFrom R r x := by
    intro x
    simp [F,IsBlackFrom,sym r x]
  have reg' (x : V) : (Finset.univ.filter (R x)).card=8 := by
    simpa only [sym x] using reg x
  have hs := Finset.sum_subtype (p := IsBlackFrom R r) (F := inferInstanceAs (Fintype (RootBlack R r))) F H
    (fun x : V => (Finset.univ.filter (fun p => R r p ∧ R p x)).card)
  have ht := R39RootBudget.actual_root_label_sum R r sym irr tri reg'
  change (∑ x ∈ F, (Finset.univ.filter (fun p => R r p ∧ R p x)).card)=56 at ht
  unfold actualLabel rootRed
  simp_rw [Finset.filter_filter]
  exact hs.symm.trans ht

theorem actual_degree_add_label (r : V)
    (sym : ∀ a b, R a b ↔ R b a)
    (reg : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card=8)
    (x : RootBlack R r) :
    (Finset.univ.filter (fun y : RootBlack R r => inside R r y x)).card+actualLabel R r x=8 := by
  let N := Finset.univ.filter (fun y : V => R y x.val)
  let B := N.filter (IsBlackFrom R r)
  let A := (rootRed R r).filter (fun y => R y x.val)
  have hA : N.filter (fun y => ¬ IsBlackFrom R r y)=A := by
    ext y
    simp only [N,A,rootRed,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨hy,hnot⟩
      have hne : y≠r := by
        intro he
        subst y
        exact x.property.2 ((sym r x.val).mp hy)
      have hr : R y r := by
        by_contra hn
        exact hnot ⟨hne,hn⟩
      exact ⟨(sym y r).mp hr,hy⟩
    · rintro ⟨hy,hr⟩
      exact ⟨hr,fun h => h.2 ((sym r y).mp hy)⟩
  have hB : B.card = (Finset.univ.filter (fun y : RootBlack R r => inside R r y x)).card := by
    have ht : ∀ y : V, y∈Finset.univ.filter (IsBlackFrom R r) ↔ IsBlackFrom R r y := by simp
    have h := Finset.sum_subtype (p := IsBlackFrom R r) (F := inferInstanceAs (Fintype (RootBlack R r))) _ ht (fun y : V => if R y x.val then (1:ℕ) else 0)
    rw [← Finset.sum_filter,← Finset.sum_filter] at h
    simp only [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at h
    simpa [B,N,Finset.filter_filter,and_comm] using h
  have hh := Finset.card_filter_add_card_filter_not (s := N) (IsBlackFrom R r)
  change B.card + (N.filter (fun y => ¬ IsBlackFrom R r y)).card = N.card at hh
  rw [hA,hB] at hh
  exact hh.trans (reg x.val)

/-- Count each actual undirected root-black edge once, by its smaller endpoint. -/
def actualEdges (r : V) : ℕ :=
  ∑ a : RootBlack R r, ∑ b : RootBlack R r, if a<b ∧ inside R r a b then 1 else 0

theorem actual_full_directed_twice (r : V)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬ R a a) :
    (∑ a : RootBlack R r, ∑ b : RootBlack R r, if inside R r a b then (1:ℕ) else 0)
      = 2*actualEdges R r := by
  let f := fun a b : RootBlack R r => if a<b ∧ inside R r a b then (1:ℕ) else 0
  have h (a b : RootBlack R r) : (if inside R r a b then (1:ℕ) else 0) = f a b+f b a := by
    rcases lt_trichotomy a b with hlt|he|hgt
    · simp [f,hlt,not_lt_of_ge hlt.le]
    · subst b
      simp [f,irr]
    · simp [f,hgt,not_lt_of_ge hgt.le,← sym a.val b.val]
  change _ = 2*(∑ a, ∑ b, f a b)
  simp only [h,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => f b a)]
  omega

theorem actual_root_black_edges_eighty (r : V)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬ R a a)
    (tri : ∀ a b c, R a b → R b c → ¬ R c a)
    (h36 : Fintype.card V=36) (h9 : HasRedPair R 9)
    (h28 : ∀ f : Fin 28 ↪ V, ∃ g : Fin 8 ↪ Fin 28,
      ∀ i j, ¬ R (f (g i)) (f (g j))) :
    actualEdges R r=80 := by
  have reg := actual_degree_eight R sym irr tri h36 h9 h28
  have hc := actual_root_black_card R r h36 (irr r) (reg r)
  have hd := R39RootBudget.actual_directed_total (V := RootBlack R r) (inside R r) (actualLabel R r)
    (fun (a b : RootBlack R r) => sym a.val b.val) hc
    (actual_root_label_total R r sym irr tri reg) (actual_degree_add_label R r sym reg)
  have he := actual_full_directed_twice R r sym irr
  rw [hd] at he
  omega

#print axioms actual_root_label_total
#print axioms actual_degree_add_label
#print axioms actual_root_black_edges_eighty
end R39CrossActual

namespace R39CrossActual
open scoped BigOperators
open R39RootActual
open R39RootBudget

/-- The no-independent-seven premise is restricted to the actual retained
graph for this x. The earlier Slack0600 wrapper assumed it on all 27 vertices. -/
theorem retained_lower_bound_scoped
    {W : Type} [Fintype W] [LinearOrder W]
    (R : W → W → Prop) [DecidableRel R] (x : W) (l : ℕ)
    (irr : ¬R x x)
    (tri : ∀ a b c, R a b → R b c → ¬ R c a)
    (ind7 : ∀ f : Fin 7 ↪ {y : W // retainedPred R x y},
      ∃ i j, i≠j ∧ R (f i).val (f j).val)
    (h27 : Fintype.card W=27)
    (degree : (Finset.univ.filter (fun y : W => R y x)).card+l=8)
    (bound : ∀ (S : Finset W), S.card=18+l →
      (∀ f : Fin 7 ↪ {y : W // y ∈ S}, ∃ i j, i≠j ∧ R (f i).val (f j).val) →
      (∀ a b c : {y : W // y ∈ S}, R a.val b.val → R b.val c.val → ¬ R c.val a.val) →
      30+7*l ≤ ∑ a ∈ S, ∑ b ∈ S, if a<b ∧ R a b then (1:ℕ) else 0) :
    30+7*l ≤ retainedRedEdgeCount R x := by
  let S := Finset.univ.filter (fun y : W => retainedPred R x y)
  have hc : S.card=18+l := actual_retained_card R x l irr h27 degree
  let e : {y : W // y∈S} ↪ {y : W // retainedPred R x y} :=
    ⟨fun y => ⟨y.val,(Finset.mem_filter.mp y.property).2⟩,
      fun _ _ h => Subtype.ext (congrArg (fun z : {y : W // retainedPred R x y} => z.val) h)⟩
  have h := bound S hc (fun f => ind7 (f.trans e))
    (fun a b c => tri a.val b.val c.val)
  simp only [S,Finset.sum_filter] at h
  convert h using 1
  unfold retainedRedEdgeCount
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : retainedPred R x a
  · simp only [ha,if_true]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : retainedPred R x b
    · simp [hb, show a ≠ x ∧ ¬ R a x from ha, show b ≠ x ∧ ¬ R b x from hb]
    · simp [hb, show a ≠ x ∧ ¬ R a x from ha, show ¬ (b ≠ x ∧ ¬ R b x) from hb]
  · simp [ha, show ¬ (a ≠ x ∧ ¬ R a x) from ha]

#print axioms retained_lower_bound_scoped
end R39CrossActual

namespace R39CrossActual
open scoped BigOperators
open R39RootActual R39RootBudget
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

/-- Actual 36-point parent through the corrected local bound gate, under
the manuscript's separate label-range premise. -/
theorem actual_root_rows_from_scoped_bounds (r : V)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬ R a a)
    (tri : ∀ a b c, R a b → R b c → ¬ R c a)
    (h36 : Fintype.card V=36) (h9 : HasRedPair R 9)
    (h28 : ∀ f : Fin 28 ↪ V, ∃ g : Fin 8 ↪ Fin 28,
      ∀ i j, ¬ R (f (g i)) (f (g j)))
    (range : ∀ x : RootBlack R r, actualLabel R r x=1 ∨
      actualLabel R r x=2 ∨ actualLabel R r x=3)
    (bound : ∀ k : ℕ, k=1 ∨ k=2 ∨ k=3 →
      ∀ (S : Finset (RootBlack R r)), S.card=18+k →
      (∀ f : Fin 7 ↪ {y : RootBlack R r // y∈S},
        ∃ i j, i≠j ∧ inside R r (f i).val (f j).val) →
      (∀ a b c : {y : RootBlack R r // y∈S},
        inside R r a.val b.val → inside R r b.val c.val → ¬ inside R r c.val a.val) →
      30+7*k ≤ ∑ a ∈ S, ∑ b ∈ S, if a<b ∧ inside R r a b then (1:ℕ) else 0) :
    ∀ x, layerEdges (inside R r) (actualLabel R r) 1 x+actualLabel R r x ≤
      layerEdges (inside R r) (actualLabel R r) 3 x+2 := by
  have reg := actual_degree_eight R sym irr tri h36 h9 h28
  have hc := actual_root_black_card R r h36 (irr r) (reg r)
  have hl := actual_root_label_total R r sym irr tri reg
  have hd := actual_degree_add_label R r sym reg
  have hs (a b : RootBlack R r) : inside R r a b ↔ inside R r b a := sym a.val b.val
  have ht (a b c : RootBlack R r) : inside R r a b → inside R r b c → ¬ inside R r c a :=
    tri a.val b.val c.val
  have hb (x : RootBlack R r) : 30+7*actualLabel R r x ≤ retainedRedEdgeCount (inside R r) x :=
    retained_lower_bound_scoped (inside R r) x (actualLabel R r x) (irr x.val) ht
      (common_black_no_independent7 R sym r x h9) hc (hd x) (bound _ (range x))
  have he (x : RootBlack R r) := actual_undirected_deletion_from_labels
    (inside R r) (actualLabel R r) x hs (fun a => irr a.val)
    (fun a b hab hax hbx => ht a b x hab hbx ((hs a x).mp hax))
    range hd hc hl
  apply actual_row_nonnegative (inside R r) (actualLabel R r) range hd (retainedRedEdgeCount (inside R r)) he
  all_goals
    intro x hx
    simpa [hx] using hb x

#print axioms actual_root_rows_from_scoped_bounds
end R39CrossActual
