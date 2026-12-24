module
public import R39ActualLabels
@[expose] public section

namespace R39Range
open scoped BigOperators
open R39RootActual R39RootBudget R39CrossActual
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem cross_label_positive (r : V)
    (sym : ∀ a b, R a b ↔ R b a) (tri : ∀ a b c, R a b → R b c → ¬ R c a)
    (reg : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card=8)
    (h9 : HasRedPair R 9) (x : RootBlack R r) :
    1≤actualLabel R r x := by
  by_contra! hn
  have hz : actualLabel R r x=0 := by omega
  have h8 : Fintype.card (Fin 8) ≤ Fintype.card {y : V // R r y} := by
    rw [Fintype.card_fin,Fintype.card_subtype]
    simpa only [sym r] using (le_of_eq (reg r).symm)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h8
  let e : {y : V // R r y} ↪ {y : V // IsBlackFrom R x.val y} := by
    refine ⟨fun y => ⟨y.val,?_,?_⟩,?_⟩
    · intro he
      exact x.property.2 ((sym r x.val).mp (he ▸ y.property))
    · intro h
      have hM : y.val ∈ (rootRed R r).filter (fun p => R p x.val) := by
        simp [rootRed,y.property,h]
      have hE : ((rootRed R r).filter (fun p => R p x.val))=∅ :=
        Finset.card_eq_zero.mp hz
      rw [hE] at hM
      exact Finset.notMem_empty _ hM
    · intro a b h
      exact Subtype.ext (congrArg (fun z : {y : V // IsBlackFrom R x.val y} => z.val) h)
  obtain ⟨i,j,_,h⟩ := black_subtype_reduce R sym x.val 8 h9 (f.trans e)
  exact tri r (f i).val (f j).val (f i).property h
    ((sym r (f j).val).mp (f j).property)

theorem cross_label_at_most_four (r : V)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (reg : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card=8)
    (h36 : Fintype.card V=36) (h9 : HasRedPair R 9)
    (h23 : ∀ f : Fin 23 ↪ V, ∃ g : Fin 7 ↪ Fin 23,
      ∀ i j, ¬ R (f (g i)) (f (g j))) (x : RootBlack R r) :
    actualLabel R r x≤4 := by
  let T := {y : RootBlack R r // retainedPred (inside R r) x y}
  have hT : Fintype.card T=18+actualLabel R r x := by
    dsimp [T]
    rw [Fintype.card_subtype]
    convert actual_retained_card (inside R r) x (actualLabel R r x) (irr x.val)
      (actual_root_black_card R r h36 (irr r) (reg r))
      (actual_degree_add_label R r sym reg x) using 1 <;> congr 1 <;> ext y <;> rw [Finset.mem_filter, Finset.mem_filter] <;> rfl
  by_contra! H
  have hc : Fintype.card (Fin 23) ≤ Fintype.card T := by
    rw [Fintype.card_fin,hT]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  let e : T ↪ V :=
    ⟨fun y => y.val.val, fun _ _ he => Subtype.ext (Subtype.ext he)⟩
  obtain ⟨g,hg⟩ := h23 (f.trans e)
  obtain ⟨i,j,_,hr⟩ := common_black_no_independent7 R sym r x h9 (g.trans f)
  exact hg i j hr

/-- Existing degree-sequence deletion census makes the weaker 59 bound sufficient.
The hypothesis uses the explicit lower-order bounds 40/32/25 after deletion. -/
theorem edges22_at_least59_arith (a4 a5 a6 m : ℕ)
    (hcard : a4+a5+a6=22) (hdeg : 4*a4+5*a5+6*a6=2*m)
    (hcensus : 56*a4+57*a5+61*a6≤22*m) : 59≤m := by omega

/-- Four-layer sum gate after specializing the actual three-walk census and
the four retained-graph edge inputs. -/
theorem four_layer_budget (b1 b2 b3 b4 T : ℕ)
    (hcard : b1+b2+b3+b4=27) (hlabel : b1+2*b2+3*b3+4*b4=56)
    (hwalk : T+2*b3+6*b4=334)
    (hlower : 13*b1+12*b2+11*b3+11*b4≤T) :
    2*b3+7*b4≤12 := by omega

theorem lambda4_terminal_arith (b3 b4 num3 T : ℕ)
    (h4 : 1≤b4) (H : 2*b3+7*b4≤12)
    (h3 : num3≤b3) (hupper : T≤8+num3) (hlower : 11≤T) : False := by omega

#print axioms cross_label_positive
#print axioms cross_label_at_most_four
#print axioms edges22_at_least59_arith
#print axioms four_layer_budget
#print axioms lambda4_terminal_arith
end R39Range

namespace R39Range
open scoped BigOperators
open R39RootBudget
variable {W : Type} [Fintype W] [DecidableEq W]

/-- The terminal column argument on the actual fourth-layer root neighborhood.
Q is the four private red neighbours of the second root in the ordinary
graph identification; it must omit that root itself. -/
theorem four_columns_contradict_budget (l : W → ℕ) (x : W) (Q : Finset W)
    (hx : l x=4) (hQ4 : Q.card=4) (hxQ : x∉Q)
    (hrange : ∀ y, l y≤4)
    (hbudget : 2*layerCard l 3+7*layerCard l 4≤12)
    (hlower : 11≤∑ y ∈ Q, l y) : False := by
  let C4 : Finset W := Finset.univ.filter (fun z => l z=4)
  let C3 : Finset W := Finset.univ.filter (fun z => l z=3)
  have hx4 : x∈C4 := by simp [C4,hx]
  have hC4 : C4.card≤1 := by
    change 2*layerCard l 3+7*C4.card≤12 at hbudget
    omega
  have hC4pos : 1≤C4.card := Finset.card_pos.mpr ⟨x,hx4⟩
  have hl3 (y : W) (hy : y∈Q) : l y≤3 := by
    by_contra! hh
    have hy4 : l y=4 := by have H := hrange y; omega
    have he : x≠y := by intro h; exact hxQ (h.symm ▸ hy)
    have hpair : ({x,y} : Finset W) ⊆ C4 := by
      intro z hz
      simp at hz
      rcases hz with rfl|rfl
      · exact hx4
      · simp [C4,hy4]
    have H := Finset.card_le_card hpair
    simp [he] at H
    omega
  have hcap : (∑ y ∈ Q, l y)≤∑ y ∈ Q, (2+if l y=3 then 1 else 0) := by
    apply Finset.sum_le_sum
    intro y hy
    have H := hl3 y hy
    split <;> omega
  rw [Finset.sum_add_distrib,Finset.sum_const,← Finset.sum_filter,
    Finset.sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,Nat.mul_one,hQ4] at hcap
  have hc : (Q.filter (fun z => l z=3)).card≤layerCard l 3 := by
    apply Finset.card_le_card (t := C3)
    intro z hz
    simpa [C3] using (Finset.mem_filter.mp hz).2
  have H := lambda4_terminal_arith (layerCard l 3) (layerCard l 4)
    (Q.filter (fun z => l z=3)).card (∑ y ∈ Q, l y) hC4pos hbudget hc
    (by omega) hlower
  exact H

#print axioms four_columns_contradict_budget
end R39Range

namespace R39Range
open scoped BigOperators
open R39RootActual R39RootBudget R39CrossActual
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_reduce_four_labels (r : V)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (reg : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card=8)
    (h36 : Fintype.card V=36) (h9 : HasRedPair R 9)
    (h23 : ∀ f : Fin 23 ↪ V, ∃ g : Fin 7 ↪ Fin 23, ∀ i j, ¬ R (f (g i)) (f (g j)))
    (T : ℕ)
    (hwalk : T+2*layerCard (actualLabel R r) 3+6*layerCard (actualLabel R r) 4=334)
    (hlower : 13*layerCard (actualLabel R r) 1+12*layerCard (actualLabel R r) 2+
      11*layerCard (actualLabel R r) 3+11*layerCard (actualLabel R r) 4≤T)
    (hcols : ∀ x : RootBlack R r, actualLabel R r x=4 →
      ∃ Q : Finset (RootBlack R r), Q.card=4 ∧ x∉Q ∧ 11≤∑ y ∈ Q, actualLabel R r y) :
    ∀ x : RootBlack R r, actualLabel R r x=1 ∨ actualLabel R r x=2 ∨ actualLabel R r x=3 := by
  let l := actualLabel R r
  have hr (x : RootBlack R r) : l x=1 ∨ l x=2 ∨ l x=3 ∨ l x=4 := by
    have hp := cross_label_positive R r sym tri reg h9 x
    have h4 := cross_label_at_most_four R r sym irr reg h36 h9 h23 x
    change 1≤l x at hp
    change l x≤4 at h4
    omega
  have hc (x : RootBlack R r) : (1 : ℕ) =
      (if l x=1 then 1 else 0)+(if l x=2 then 1 else 0)+
      (if l x=3 then 1 else 0)+(if l x=4 then 1 else 0) := by
    rcases hr x with h|h|h|h <;> simp [h]
  have hw (x : RootBlack R r) : l x =
      (if l x=1 then 1 else 0)+(if l x=2 then 2 else 0)+
      (if l x=3 then 3 else 0)+(if l x=4 then 4 else 0) := by
    rcases hr x with h|h|h|h <;> simp [h]
  have hcs := Finset.sum_congr (rfl : (Finset.univ : Finset (RootBlack R r)) = Finset.univ)
    (fun x _ => hc x)
  have hws := Finset.sum_congr (rfl : (Finset.univ : Finset (RootBlack R r)) = Finset.univ)
    (fun x _ => hw x)
  have hc27 := actual_root_black_card R r h36 (irr r) (reg r)
  have hw56 := actual_root_label_total R r sym irr tri reg
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
    Finset.card_univ, Nat.nsmul_eq_mul, Nat.mul_one, hc27] at hcs
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
    Nat.nsmul_eq_mul, Nat.mul_one] at hws
  change 27=layerCard l 1+layerCard l 2+layerCard l 3+layerCard l 4 at hcs
  change (∑ x, actualLabel R r x)=
    layerCard l 1+layerCard l 2*2+layerCard l 3*3+layerCard l 4*4 at hws
  rw [hw56] at hws
  have hh : 2*layerCard l 3+7*layerCard l 4≤12 := four_layer_budget
    (layerCard l 1) (layerCard l 2) (layerCard l 3) (layerCard l 4) T
    hcs.symm (by omega) hwalk hlower
  intro x
  rcases hr x with h|h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · obtain ⟨Q,hQ,hnot,hT⟩ := hcols x h
    exact False.elim (four_columns_contradict_budget l x Q h hQ hnot
      (cross_label_at_most_four R r sym irr reg h36 h9 h23) hh hT)

#print axioms actual_reduce_four_labels
end R39Range

namespace R39Range
open scoped BigOperators
open R39RootActual R39RootBudget R39CrossActual
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

/-- Saturation on the actual root graph. The corrected row inequality and
the separately proved all-four-singleton gate are explicit inputs. -/
theorem actual_saturation_after_rows (r : V)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬ R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h36 : Fintype.card V=36)
    (reg : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card=8)
    (range : ∀ x : RootBlack R r, actualLabel R r x=1 ∨
      actualLabel R r x=2 ∨ actualLabel R r x=3)
    (rows : ∀ x, layerEdges (inside R r) (actualLabel R r) 1 x+actualLabel R r x ≤
      layerEdges (inside R r) (actualLabel R r) 3 x+2)
    (h4 : layerCard (actualLabel R r) 1=4) :
    layerCard (actualLabel R r) 2=17 ∧ layerCard (actualLabel R r) 3=6 ∧
      ∀ x, layerEdges (inside R r) (actualLabel R r) 3 x+2 =
        layerEdges (inside R r) (actualLabel R r) 1 x+actualLabel R r x :=
  actual_root_saturation (inside R r) (actualLabel R r) (fun a b => sym a.val b.val)
    range (actual_root_black_card R r h36 (irr r) (reg r))
    (actual_root_label_total R r sym irr tri reg) (actual_degree_add_label R r sym reg)
    rows h4

#print axioms actual_saturation_after_rows
end R39Range
