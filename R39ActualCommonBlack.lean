module
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
@[expose] public section


namespace R39RootActual

variable {V : Type*}
def HasRedPair (R : V → V → Prop) (k : ℕ) : Prop :=
  ∀ f : Fin k ↪ V, ∃ i j, i ≠ j ∧ R (f i) (f j)

def IsBlackFrom (R : V → V → Prop) (x y : V) : Prop := y ≠ x ∧ ¬ R y x

theorem black_subtype_reduce (R : V → V → Prop) (sym : ∀ a b, R a b ↔ R b a)
    (x : V) (k : ℕ) (h : HasRedPair R (k+1)) :
    HasRedPair (fun a b : {y : V // IsBlackFrom R x y} => R a.val b.val) k := by
  intro f
  let e : Fin (k+1) ↪ V :=
    ⟨Fin.cons x (fun j => (f j).val), by
      intro a
      refine Fin.cases ?_ (fun i => ?_) a
      · intro b
        refine Fin.cases ?_ (fun j => ?_) b
        · simp
        · intro he
          exact False.elim ((f j).property.1 (by simpa using he.symm))
      · intro b
        refine Fin.cases ?_ (fun j => ?_) b
        · intro he
          exact False.elim ((f i).property.1 (by simpa using he))
        · intro he
          have H : (f i).val=(f j).val := by simpa using he
          exact congrArg Fin.succ (f.injective (Subtype.ext H))⟩
  obtain ⟨i,j,hn,hr⟩ := h e
  revert j hn hr
  refine Fin.cases ?_ (fun i => ?_) i
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · intro hn; exact False.elim (hn rfl)
    · intro _ hr
      change R x (f j).val at hr
      exact False.elim ((f j).property.2 ((sym x (f j).val).mp hr))
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · intro _ hr
      change R (f i).val x at hr
      exact False.elim ((f i).property.2 hr)
    · intro hn hr
      exact ⟨i,j,fun h => hn (congrArg Fin.succ h),by change R (f i).val (f j).val at hr; exact hr⟩

theorem common_black_no_independent7 (R : V → V → Prop)
    (sym : ∀ a b, R a b ↔ R b a) (r : V) (x : {z : V // IsBlackFrom R r z})
    (h : HasRedPair R 9) :
    HasRedPair
      (fun a b : {y : {z : V // IsBlackFrom R r z} //
          IsBlackFrom (fun u v => R u.val v.val) x y} => R a.val.val b.val.val) 7 :=
  black_subtype_reduce (fun u v => R u.val v.val) (fun u v => sym u.val v.val) x 7
    (black_subtype_reduce R sym r 8 h)

#print axioms black_subtype_reduce
#print axioms common_black_no_independent7
end R39RootActual

namespace R39RootActual
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (R : V → V → Prop) [DecidableRel R]
instance (r : V) : DecidablePred (IsBlackFrom R r) := fun x => by
  unfold IsBlackFrom
  infer_instance

theorem actual_root_black_card (r : V)
    (h36 : Fintype.card V=36) (irr : ¬ R r r)
    (hr : (Finset.univ.filter (fun y : V => R y r)).card=8) :
    Fintype.card {x : V // IsBlackFrom R r x}=27 := by
  rw [Fintype.card_subtype]
  let s : Finset V := Finset.univ.filter (fun y : V => R y r)
  have hnot : r ∉ s := by simp [s,irr]
  have hIns : Finset.univ.filter (fun y : V => y = r ∨ R y r) = insert r s := by
    ext y
    simp [s]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset V)) (fun y => y=r ∨ R y r)
  rw [hIns,Finset.card_insert_of_notMem hnot,Finset.card_univ,h36] at hsum
  have heq : (Finset.univ.filter (fun y : V => ¬ (y = r ∨ R y r))) =
      (Finset.univ.filter (fun y : V => IsBlackFrom R r y)) := by
    ext y
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ,true_and,IsBlackFrom,not_or]
  rw [heq] at hsum
  change s.card=8 at hr
  omega

end R39RootActual
#print axioms R39RootActual.actual_root_black_card

namespace R39RootActual
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (R : V → V → Prop) [DecidableRel R]

theorem red_black_vertex_census (r : V) (irr : ¬ R r r) :
    (Finset.univ.filter (fun y : V => R y r)).card + 1 +
      Fintype.card {y : V // IsBlackFrom R r y} = Fintype.card V := by
  rw [Fintype.card_subtype]
  let s : Finset V := Finset.univ.filter (fun y : V => R y r)
  have hnot : r ∉ s := by simp [s,irr]
  have hIns : Finset.univ.filter (fun y : V => y = r ∨ R y r) = insert r s := by
    ext y
    simp [s]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset V)) (fun y => y=r ∨ R y r)
  rw [hIns,Finset.card_insert_of_notMem hnot,Finset.card_univ] at hsum
  have heq : (Finset.univ.filter (fun y : V => ¬ (y = r ∨ R y r))) =
      (Finset.univ.filter (fun y : V => IsBlackFrom R r y)) := by
    ext y
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ,true_and,IsBlackFrom,not_or]
  rw [heq] at hsum
  exact hsum

/-- The exact degree 8 follows on the real 36-vertex type. The only imported
Ramsey-number input is the independent-8 consequence for actual embedded
28-sets, already under the global triangle-free hypothesis. -/
theorem actual_degree_eight (sym : ∀ a b, R a b ↔ R b a)
    (irr : ∀ a, ¬ R a a) (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h36 : Fintype.card V=36) (h9 : HasRedPair R 9)
    (h28 : ∀ f : Fin 28 ↪ V, ∃ g : Fin 8 ↪ Fin 28,
      ∀ i j, ¬ R (f (g i)) (f (g j))) (r : V) :
    (Finset.univ.filter (fun y : V => R y r)).card=8 := by
  have hle : (Finset.univ.filter (fun y : V => R y r)).card≤8 := by
    by_contra! hgt
    have hc : Fintype.card (Fin 9) ≤ Fintype.card {x : V // R x r} := by
      rw [Fintype.card_fin,Fintype.card_subtype]
      omega
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
    let e : {x : V // R x r} ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
    obtain ⟨i,j,_,h⟩ := h9 (f.trans e)
    exact (tri (f i).val (f j).val r h (f j).property) ((sym r (f i).val).mpr (f i).property)
  have hge : 8≤(Finset.univ.filter (fun y : V => R y r)).card := by
    by_contra! hlt
    have census := red_black_vertex_census R r (irr r)
    have hc : Fintype.card (Fin 28) ≤ Fintype.card {x : V // IsBlackFrom R r x} := by
      rw [Fintype.card_fin]
      omega
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
    let e : {x : V // IsBlackFrom R r x} ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
    obtain ⟨g,hg⟩ := h28 (f.trans e)
    obtain ⟨i,j,_,hr⟩ := black_subtype_reduce R sym r 8 h9 (g.trans f)
    exact hg i j hr
  omega

#print axioms actual_degree_eight
end R39RootActual
