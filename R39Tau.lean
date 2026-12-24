module
public import R39ActualRange
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section

namespace R39Tau
open scoped BigOperators
open R39RootActual R39RootBudget R39CrossActual R39Range
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

def tau (r : V) (x : RootBlack R r) : ℕ :=
  ∑ q ∈ Finset.univ.filter (fun q : RootBlack R r => inside R r q x), actualLabel R r q

theorem tau_sum_defect (r : V)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (reg : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card=8)
    (h36 : Fintype.card V=36)
    (hrange : ∀ x : RootBlack R r, 1≤actualLabel R r x ∧ actualLabel R r x≤4) :
    (∑ x : RootBlack R r, tau R r x) +
       2*layerCard (actualLabel R r) 3+6*layerCard (actualLabel R r) 4=334 := by
  let l := actualLabel R r
  let D := fun q : RootBlack R r => (Finset.univ.filter (fun x => inside R r x q)).card
  have hD : ∀ q, D q+l q=8 := actual_degree_add_label R r sym reg
  have hsum : (∑ x : RootBlack R r, tau R r x) = ∑ q : RootBlack R r, D q*l q := by
    unfold tau
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    simp_rw [show ∀ x : RootBlack R r, inside R r q x ↔ inside R r x q from
      fun x => sym q.val x.val]
    rw [← Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul]
  have hpt (x : RootBlack R r) : D x*l x+(if l x=3 then 2 else 0)+
      (if l x=4 then 6 else 0)=5*l x+2 := by
    have H := hD x
    obtain ⟨h1,h4⟩ := hrange x
    change 1≤l x at h1
    change l x≤4 at h4
    have h : l x=1 ∨ l x=2 ∨ l x=3 ∨ l x=4 := by omega
    rcases h with h|h|h|h <;> rw [h] at H ⊢ <;> norm_num <;> omega
  have HH := Finset.sum_congr (rfl : (Finset.univ : Finset (RootBlack R r))=Finset.univ)
    (fun x _ => hpt x)
  have h56 : (∑ x : RootBlack R r, l x)=56 := actual_root_label_total R r sym irr tri reg
  have h27 := actual_root_black_card R r h36 (irr r) (reg r)
  simp_rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,
    Nat.nsmul_eq_mul,Finset.card_univ,h27] at HH
  -- Only the right-hand constant and the two marker cardinalities remain.
  change _ + layerCard l 3*2 + layerCard l 4*6 = _ at HH
  rw [← Finset.mul_sum,h56] at HH
  rw [hsum]
  change _+2*layerCard l 3+6*layerCard l 4=334
  omega

/-- τ is a column sum over the actual four-point Q at a fourth-layer vertex. -/
theorem tau_four_columns (r : V) (sym : ∀ a b, R a b ↔ R b a)
    (reg : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card=8)
    (irr : ∀ a, ¬R a a) (x : RootBlack R r) (hx : actualLabel R r x=4) :
    ∃ Q : Finset (RootBlack R r), Q.card=4 ∧ x∉Q ∧
      tau R r x=∑ q ∈ Q, actualLabel R r q := by
  let Q := Finset.univ.filter (fun q : RootBlack R r => inside R r q x)
  have h := actual_degree_add_label R r sym reg x
  change Q.card+actualLabel R r x=8 at h
  refine ⟨Q,by omega,?_,rfl⟩
  simp [Q,irr]

#print axioms tau_sum_defect
#print axioms tau_four_columns
end R39Tau

namespace R39Tau
open scoped BigOperators
open R39RootActual R39RootBudget R39CrossActual R39Range
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

/-- Direct weighted deletion on the true root-black graph, before any
exclusion of label four. -/
theorem actual_tau_retained_identity (r : V)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (reg : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card=8)
    (h36 : Fintype.card V=36) (x : RootBlack R r) :
    retainedRedEdgeCount (inside R r) x=16+8*actualLabel R r x+tau R r x := by
  let l := actualLabel R r
  let Q := Finset.univ.filter (fun q : RootBlack R r => inside R r q x)
  let D := fun q : RootBlack R r => (Finset.univ.filter (fun y => inside R r y q)).card
  have hs (a b : RootBlack R r) : inside R r a b ↔ inside R r b a := sym a.val b.val
  have hd : ∀ q, D q+l q=8 := actual_degree_add_label R r sym reg
  have h_del :
      (∑ a : RootBlack R r, ∑ b : RootBlack R r,
        if inside R r a b ∧ inside R r a x then (1:ℕ) else 0) = ∑ a ∈ Q,D a := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : inside R r a x
    · simp only [h,and_true,if_true]
      simp_rw [hs a]
      rw [← Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
    · simp [h]
  have hwhole := actual_directed_total (inside R r) l hs
    (actual_root_black_card R r h36 (irr r) (reg r))
    (actual_root_label_total R r sym irr tri reg) hd
  have hstep := triangle_free_deletion_directed (inside R r) x hs
    (fun a b hab hax hbx => tri a.val b.val x.val hab hbx ((hs a x).mp hax))
  have hrest : (∑ a : RootBlack R r, ∑ b : RootBlack R r,
      if inside R r a b ∧ (a ≠ x ∧ ¬inside R r a x) ∧ (b ≠ x ∧ ¬inside R r b x)
      then (1:ℕ) else 0)=2*retainedRedEdgeCount (inside R r) x :=
    by
      convert actual_retained_directed_twice (inside R r) x hs (fun a => irr a.val) using 1
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      congr 1
      all_goals exact Subsingleton.elim _ _
  rw [hwhole,hrest,h_del] at hstep
  have hsum : (∑ a ∈ Q,D a)+tau R r x=8*Q.card := by
    change (∑ a ∈ Q,D a)+(∑ a ∈ Q,l a)=8*Q.card
    rw [← Finset.sum_add_distrib]
    simp [hd,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
  have hQ : Q.card+l x=8 := hd x
  change retainedRedEdgeCount (inside R r) x=16+8*l x+tau R r x
  omega

#print axioms actual_tau_retained_identity
end R39Tau

namespace R39Tau
open scoped BigOperators
open R39RootActual R39RootBudget R39CrossActual R39Range
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

def floorE (k : ℕ) : ℕ := if k=1 then 37 else if k=2 then 44 else if k=3 then 51 else 59
def floorT (k : ℕ) : ℕ := if k=1 then 13 else if k=2 then 12 else 11
def PublishedBounds (r : V) : Prop :=
    ∀ k : ℕ, 1≤k → k≤4 →
      ∀ (S : Finset (RootBlack R r)), S.card=18+k →
      (∀ f : Fin 7 ↪ {y : RootBlack R r // y∈S},
        ∃ i j, i≠j ∧ inside R r (f i).val (f j).val) →
      (∀ a b c : {y : RootBlack R r // y∈S},
        inside R r a.val b.val → inside R r b.val c.val → ¬ inside R r c.val a.val) →
      floorE k ≤ ∑ a ∈ S, ∑ b ∈ S, if a<b ∧ inside R r a b then (1:ℕ) else 0

theorem actual_tau_point_floor (r : V)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (reg : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card=8)
    (h36 : Fintype.card V=36) (h9 : HasRedPair R 9)
    (bound : PublishedBounds R r) (x : RootBlack R r)
    (hx1 : 1≤actualLabel R r x) (hx4 : actualLabel R r x≤4) :
    floorT (actualLabel R r x)≤tau R r x := by
  let L := actualLabel R r x
  let A := inside R r
  let S := Finset.univ.filter (fun y : RootBlack R r => retainedPred A x y)
  have hc : S.card=18+L := by
    unfold S
    convert actual_retained_card A x L (irr x.val)
      (actual_root_black_card R r h36 (irr r) (reg r))
      (actual_degree_add_label R r sym reg x) using 1 <;> congr 1 <;> ext y <;> rw [Finset.mem_filter, Finset.mem_filter] <;> rfl
  let e : {y : RootBlack R r // y∈S} ↪ {y : RootBlack R r // retainedPred A x y} :=
    ⟨fun y => ⟨y.val,(Finset.mem_filter.mp y.property).2⟩,
      fun _ _ h => Subtype.ext (congrArg (fun z : {y : RootBlack R r // retainedPred A x y} => z.val) h)⟩
  have h := bound L hx1 hx4 S hc
    (fun f => common_black_no_independent7 R sym r x h9 (f.trans e))
    (fun a b c => tri a.val.val b.val.val c.val.val)
  have hcE : (∑ a ∈ S, ∑ b ∈ S, if a<b ∧ A a b then (1:ℕ) else 0)=retainedRedEdgeCount A x := by
    simp only [S,Finset.sum_filter]
    unfold retainedRedEdgeCount
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : retainedPred A x a
    · simp only [ha,if_true]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : retainedPred A x b
      · simp [hb, show a ≠ x ∧ ¬ A a x from ha, show b ≠ x ∧ ¬ A b x from hb]
      · simp [hb, show a ≠ x ∧ ¬ A a x from ha, show ¬ (b ≠ x ∧ ¬ A b x) from hb]
    · simp [ha, show ¬ (a ≠ x ∧ ¬ A a x) from ha]
  rw [hcE,actual_tau_retained_identity R r sym irr tri reg h36 x] at h
  change floorE L≤16+8*L+tau R r x at h
  change floorT L≤tau R r x
  have H : L=1 ∨ L=2 ∨ L=3 ∨ L=4 := by
    change 1≤L at hx1
    change L≤4 at hx4
    omega
  rcases H with hL|hL|hL|hL <;> rw [hL] at h ⊢ <;> norm_num [floorE,floorT] at h ⊢ <;> omega

#print axioms actual_tau_point_floor
end R39Tau

namespace R39Tau
open scoped BigOperators
open R39RootActual R39RootBudget R39CrossActual R39Range
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

/-- Every term of τ is an actual cross-edge between the two private red
neighborhoods. The right sum keeps the explicit exclusion of common red. -/
theorem actual_tau_cross_edges (r : V) (x : RootBlack R r)
    (sym : ∀ a b, R a b ↔ R b a)
    (tri : ∀ a b c, R a b → R b c → ¬ R c a) :
    tau R r x =
      ∑ q ∈ Finset.univ.filter (fun q : RootBlack R r => inside R r q x),
        (((rootRed R r).filter (fun p => ¬ R p x.val)).filter (fun p => R p q.val)).card := by
  unfold tau
  apply Finset.sum_congr rfl
  intro q hq
  have hqx : R q.val x.val := (Finset.mem_filter.mp hq).2
  unfold actualLabel
  congr 1
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hp,hpq⟩
    exact ⟨⟨hp,fun hpx => tri p q.val x.val hpq hqx ((sym p x.val).mp hpx)⟩,hpq⟩
  · rintro ⟨⟨hp,_⟩,hpq⟩
    exact ⟨hp,hpq⟩

/-- All three previous graph-specific four-layer certificate inputs are now
instantiated on one and the same actual root-black graph. -/
theorem actual_label_one_two_three (r : V)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (reg : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card=8)
    (h36 : Fintype.card V=36) (h9 : HasRedPair R 9)
    (h23 : ∀ f : Fin 23 ↪ V, ∃ g : Fin 7 ↪ Fin 23, ∀ i j, ¬ R (f (g i)) (f (g j)))
    (bound : PublishedBounds R r) :
    ∀ x : RootBlack R r, actualLabel R r x=1 ∨ actualLabel R r x=2 ∨ actualLabel R r x=3 := by
  let l := actualLabel R r
  have hr (x : RootBlack R r) : 1≤l x ∧ l x≤4 :=
    ⟨cross_label_positive R r sym tri reg h9 x,
     cross_label_at_most_four R r sym irr reg h36 h9 h23 x⟩
  have Hpt (x : RootBlack R r) : floorT (l x)≤tau R r x :=
    actual_tau_point_floor R r sym irr tri reg h36 h9 bound x (hr x).1 (hr x).2
  have hrewrite (x : RootBlack R r) : floorT (l x)=
      (if l x=1 then 13 else 0)+(if l x=2 then 12 else 0)+
      (if l x=3 then 11 else 0)+(if l x=4 then 11 else 0) := by
    have ⟨ha,hb⟩ := hr x
    have H : l x=1 ∨ l x=2 ∨ l x=3 ∨ l x=4 := by omega
    rcases H with H|H|H|H <;> simp [H,floorT]
  have HH := Finset.sum_le_sum (s := (Finset.univ : Finset (RootBlack R r)))
    (fun x _ => Hpt x)
  simp_rw [hrewrite,Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,
    Nat.nsmul_eq_mul] at HH
  change layerCard l 1*13+layerCard l 2*12+layerCard l 3*11+layerCard l 4*11 ≤ _ at HH
  apply actual_reduce_four_labels R r sym irr tri reg h36 h9 h23
    (∑ x : RootBlack R r, tau R r x) (tau_sum_defect R r sym irr tri reg h36 hr)
  · change 13*layerCard l 1+12*layerCard l 2+11*layerCard l 3+11*layerCard l 4 ≤ _
    omega
  · intro x hx
    obtain ⟨Q,hcard,hn,ht⟩ := tau_four_columns R r sym reg irr x hx
    have H := Hpt x
    rw [ht,show floorT (l x)=11 by simp [l,hx,floorT]] at H
    exact ⟨Q,hcard,hn,H⟩

#print axioms actual_tau_cross_edges
#print axioms actual_label_one_two_three
end R39Tau

namespace R39Tau
open scoped BigOperators
open R39RootActual R39RootBudget R39CrossActual R39Range
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_rows_after_label_four_exclusion (r : V)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h36 : Fintype.card V=36) (h9 : HasRedPair R 9)
    (h28 : ∀ f : Fin 28 ↪ V, ∃ g : Fin 8 ↪ Fin 28,
      ∀ i j, ¬ R (f (g i)) (f (g j)))
    (h23 : ∀ f : Fin 23 ↪ V, ∃ g : Fin 7 ↪ Fin 23, ∀ i j, ¬ R (f (g i)) (f (g j)))
    (bound : PublishedBounds R r) :
    ∀ x, layerEdges (inside R r) (actualLabel R r) 1 x+actualLabel R r x ≤
      layerEdges (inside R r) (actualLabel R r) 3 x+2 := by
  have reg := actual_degree_eight R sym irr tri h36 h9 h28
  have hr := actual_label_one_two_three R r sym irr tri reg h36 h9 h23 bound
  apply actual_root_rows_from_scoped_bounds R r sym irr tri h36 h9 h28 hr
  intro k hk S hS hi ht
  have hlo : 1≤k := by omega
  have hhi : k≤4 := by omega
  have H := bound k hlo hhi S hS hi ht
  rcases hk with hk|hk|hk <;> subst k <;> simpa [floorE] using H

#print axioms actual_rows_after_label_four_exclusion
end R39Tau
