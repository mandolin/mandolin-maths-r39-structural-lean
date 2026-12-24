module
public import R39Skeleton
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section


open scoped BigOperators
namespace R39MatchingActual
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (R : V → V → Prop) [DecidableRel R]

def Outside (u v : V) (e : Fin 7 × Bool ↪ V) :=
  {w : V // w ≠ u ∧ w ≠ v ∧ ∀ i b, w ≠ e (i,b)}

noncomputable def partition (u v : V) (e : Fin 7 × Bool ↪ V)
    (huv : u ≠ v) (heu : ∀ k, e k ≠ u) (hev : ∀ k, e k ≠ v) :
    (Bool ⊕ ((Fin 7 × Bool) ⊕ Outside u v e)) ≃ V := by
  classical
  let m : (Bool ⊕ ((Fin 7 × Bool) ⊕ Outside u v e)) → V
    | .inl false => u | .inl true => v
    | .inr (.inl k) => e k
    | .inr (.inr w) => w.val
  refine Equiv.ofBijective m ⟨?_,?_⟩
  · intro x y h
    rcases x with (b|k|w) <;> rcases y with (c|l|z)
    · cases b <;> cases c <;> simp_all [m, Ne.symm huv]
    · cases b <;> simp_all [m, Ne.symm (heu l),Ne.symm (hev l)]
    · cases b <;> simp_all [m,Ne.symm z.property.1,Ne.symm z.property.2.1]
    · cases c <;> simp_all [m,heu k,hev k]
    · exact congrArg (Sum.inr ∘ Sum.inl) (e.injective h)
    · exact (z.property.2.2 k.1 k.2 h.symm).elim
    · cases c <;> simp_all [m,w.property.1,w.property.2.1]
    · exact (w.property.2.2 l.1 l.2 h).elim
    · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext h)
  · intro z
    by_cases hu : z = u
    · exact ⟨Sum.inl false,hu.symm⟩
    by_cases hv : z = v
    · exact ⟨Sum.inl true,hv.symm⟩
    by_cases he : ∃ i b, z = e (i,b)
    · obtain ⟨i,b,h⟩ := he
      exact ⟨Sum.inr (Sum.inl (i,b)),h.symm⟩
    · exact ⟨Sum.inr (Sum.inr ⟨z,hu,hv,fun i b h => he ⟨i,b,h⟩⟩),rfl⟩

noncomputable instance (u v : V) (e : Fin 7 × Bool ↪ V) :
    Fintype (Outside u v e) := by
  classical
  unfold Outside
  infer_instance

theorem outside_twenty (u v : V) (e : Fin 7 × Bool ↪ V)
    (huv : u ≠ v) (heu : ∀ k, e k ≠ u) (hev : ∀ k, e k ≠ v)
    (h36 : Fintype.card V = 36) :
    Fintype.card (Outside u v e) = 20 := by
  have hc := Fintype.card_congr (partition u v e huv heu hev)
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,h36] at hc
  omega

theorem degree_partition (u v : V) (e : Fin 7 × Bool ↪ V)
    (huv : u ≠ v) (heu : ∀ k, e k ≠ u) (hev : ∀ k, e k ≠ v) (x : V) :
    (Finset.univ.filter (R x)).card =
      (if R x u then 1 else 0) + (if R x v then 1 else 0) +
      (Finset.univ.filter (fun k : Fin 7 × Bool => R x (e k))).card +
      (Finset.univ.filter (fun w : Outside u v e => R x w.val)).card := by
  classical
  let E := partition u v e huv heu hev
  have h := Equiv.sum_comp E (fun z : V => if R x z then (1:ℕ) else 0)
  simp only [Finset.card_filter]
  rw [←h,Fintype.sum_sum_type,Fintype.sum_sum_type]
  have hroot : (∑ b : Bool, if R x (E (Sum.inl b)) then (1:ℕ) else 0) =
      (if R x u then 1 else 0) + (if R x v then 1 else 0) := by
    rw [Fintype.sum_bool]
    change (if R x v then (1:ℕ) else 0) + (if R x u then 1 else 0) = _
    exact Nat.add_comm _ _
  rw [hroot]
  change _ + ((∑ k : Fin 7 × Bool, if R x (e k) then (1:ℕ) else 0) +
    (∑ w : Outside u v e, if R x w.val then (1:ℕ) else 0)) = _
  exact (Nat.add_assoc _ _ _).symm

#print axioms outside_twenty
#print axioms degree_partition
end R39MatchingActual
namespace R39MatchingActual
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (R : V → V → Prop) [DecidableRel R]

theorem endpoint_external_six (u v : V) (e : Fin 7 × Bool ↪ V)
    (huv : u ≠ v) (heu : ∀ k, e k ≠ u) (hev : ∀ k, e k ≠ v)
    (hroots : ∀ k : Fin 7 × Bool, (R (e k) u ↔ k.2 = false) ∧
      (R (e k) v ↔ k.2 = true))
    (hsym : ∀ a b, R a b ↔ R b a)
    (hmatch : ∀ k l : Fin 7 × Bool, R (e k) (e l) ↔ k.1 = l.1 ∧ k.2 ≠ l.2)
    (h8 : ∀ x, (Finset.univ.filter (R x)).card = 8)
    (k : Fin 7 × Bool) :
    (Finset.univ.filter (fun w : Outside u v e => R w.val (e k))).card = 6 := by
  classical
  rcases k with ⟨i,b⟩
  have hpart := degree_partition R u v e huv heu hev (e (i,b))
  rw [h8] at hpart
  have hsingle : (Finset.univ.filter (fun l : Fin 7 × Bool => R (e (i,b)) (e l))) =
      {(i,!b)} := by
    ext l
    rcases l with ⟨j,c⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,hmatch,
      Prod.mk.injEq]
    cases b <;> cases c <;> simp <;> exact eq_comm
  rw [hsingle,Finset.card_singleton] at hpart
  have hsame : (Finset.univ.filter (fun w : Outside u v e => R w.val (e (i,b)))) =
      (Finset.univ.filter (fun w : Outside u v e => R (e (i,b)) w.val)) := by
    ext w
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,hsym w.val (e (i,b))]
  rw [hsame]
  have ⟨hU,hV⟩ := hroots (i,b)
  cases b
  · have h1 : R (e (i,false)) u := hU.mpr rfl
    have h2 : ¬ R (e (i,false)) v := fun h => Bool.false_ne_true (hV.mp h)
    simp only [if_pos h1,if_neg h2] at hpart
    omega
  · have h1 : ¬ R (e (i,true)) u := fun h => Bool.noConfusion (hU.mp h)
    have h2 : R (e (i,true)) v := hV.mpr rfl
    simp only [if_neg h1,if_pos h2] at hpart
    omega

theorem side_card_cap (u v : V) (e : Fin 7 × Bool ↪ V)
    (hside : ∀ i : Fin 7, R u (e (i,false)) ∧ R v (e (i,true)))
    (hcap : ∀ w : Outside u v e, ∀ a ∈ ({u,v} : Finset V),
      (Finset.univ.filter (fun z => R a z ∧ R w.val z)).card ≤ 3)
    (w : Outside u v e) (b : Bool) :
    (Finset.univ.filter (fun i : Fin 7 => R w.val (e (i,b)))).card ≤ 3 := by
  classical
  let a := if b then v else u
  let f : Fin 7 ↪ V := ⟨fun i => e (i,b), fun _ _ h => congrArg Prod.fst (e.injective h)⟩
  let I := Finset.univ.filter (fun i : Fin 7 => R w.val (e (i,b)))
  have hs : I.map f ⊆ Finset.univ.filter (fun z => R a z ∧ R w.val z) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, (Finset.mem_filter.mp hi).2⟩
    cases b
    · change R u (e (i,false))
      exact (hside i).1
    · change R v (e (i,true))
      exact (hside i).2
  have ha : a ∈ ({u,v} : Finset V) := by cases b <;> simp [a]
  have hh := (Finset.card_le_card hs).trans (hcap w a ha)
  simpa only [Finset.card_map] using hh

#print axioms endpoint_external_six
#print axioms side_card_cap
end R39MatchingActual
namespace R39MatchingActual
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (R : V → V → Prop) [DecidableRel R]

def tag (u v : V) (e : Fin 7 × Bool ↪ V) (w : Outside u v e) (i : Fin 7) :
    Option Bool := if R w.val (e (i,false)) then some true
      else if R w.val (e (i,true)) then some false else none

theorem tag_marker (u v : V) (e : Fin 7 × Bool ↪ V)
    (sym : ∀ a b, R a b ↔ R b a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (hmate : ∀ i, R (e (i,false)) (e (i,true)))
    (w : Outside u v e) (i : Fin 7) (b : Bool) :
    tag R u v e w i = some b ↔ R w.val (e (i,!b)) := by
  have hno : R w.val (e (i,false)) → ¬R w.val (e (i,true)) := by
    intro hf ht
    exact (tri _ _ _ hf (hmate i)) ((sym _ _).mp ht)
  cases b <;> by_cases h : R w.val (e (i,false)) <;>
    by_cases h' : R w.val (e (i,true)) <;> simp_all [tag]

theorem outside_hit_count (u v : V) (e : Fin 7 × Bool ↪ V)
    (sym : ∀ a b, R a b ↔ R b a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (hmate : ∀ i, R (e (i,false)) (e (i,true)))
    (w : Outside u v e) :
    (Finset.univ.filter (fun k : Fin 7 × Bool => R w.val (e k))).card =
      (Finset.univ.filter (fun i => tag R u v e w i ≠ none)).card := by
  classical
  simp only [Finset.card_filter]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  have hno : R w.val (e (i,false)) → ¬R w.val (e (i,true)) := by
    intro hf ht
    exact (tri _ _ _ hf (hmate i)) ((sym _ _).mp ht)
  by_cases h : R w.val (e (i,false)) <;>
    by_cases h' : R w.val (e (i,true)) <;> simp_all [tag]

theorem actual_outside_degree (u v : V) (e : Fin 7 × Bool ↪ V)
    (huv : u ≠ v) (heu : ∀ k, e k ≠ u) (hev : ∀ k, e k ≠ v)
    (sym : ∀ a b, R a b ↔ R b a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (hmate : ∀ i, R (e (i,false)) (e (i,true)))
    (h8 : ∀ x, (Finset.univ.filter (R x)).card = 8)
    (hblack : ∀ w : Outside u v e, ¬R w.val u ∧ ¬R w.val v)
    (w : Outside u v e) :
    (Finset.univ.filter (fun z : Outside u v e => R w.val z.val)).card +
      (Finset.univ.filter (fun i => tag R u v e w i ≠ none)).card = 8 := by
  have h := degree_partition R u v e huv heu hev w.val
  rw [h8, outside_hit_count R u v e sym tri hmate w] at h
  simp only [if_neg (hblack w).1, if_neg (hblack w).2, Nat.zero_add] at h
  omega

#print axioms tag_marker
#print axioms outside_hit_count
#print axioms actual_outside_degree
end R39MatchingActual
namespace R39StarPair
variable {V : Type*}

/-- A true shared private double-label is symmetric. In the actual P4 chart,
the degree-two private row is exactly the only private row adjacent to both
the center and such a second cross-column. -/
theorem actual_private_p4_pair_impossible
    (R : V → V → Prop) (inA : V → Prop) (zeta : V) (p : Fin 3 ↪ V)
    (d : Fin 3 → Fin 3) (x : Fin 3 → V)
    (hd : ∀ i, d i ≠ i)
    (hx : ∀ i, x i ≠ zeta ∧ R (x i) (p i) ∧ R (x i) (p (d i)))
    (hP4 : ∀ i j : Fin 3, i ≠ j → ∀ y : V, y ≠ zeta →
      R y (p i) → R y (p j) → inA (p j) → j = d i)
    (hA : ∀ i, inA (p i)) : False := by
  have hinv : Function.Involutive d := by
    intro i
    obtain ⟨h0,h1,h2⟩ := hx i
    exact (hP4 (d i) i (hd i) (x i) h0 h2 h1 (hA i)).symm
  have hfinite : ∀ f : Fin 3 → Fin 3, (∀ i, f i ≠ i) →
      (∀ i, f (f i) = i) → False := by decide
  exact hfinite d hd hinv

#print axioms actual_private_p4_pair_impossible
end R39StarPair
