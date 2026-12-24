module
public import R39MuStraight
public import Mathlib.Data.Fin.SuccPred
@[expose] public section


namespace R39MuP3
open R39MuNames R39LowClassification R39MuStraight
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_case_p3_left_no (E : Vert ↪ V) (j : Fin 6)
    (edge : ∀ a b, R (E a) (E b) ↔ Adj (insert (none,some j) matchingSix) a b)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (W : Finset V) (wOut : ∀ w∈W, ∀ k, w≠E k)
    (h20 : W.card=20)
    (hiso : ∀ b : Bool, (W.filter (fun w => R w (E (none,b)))).card≤7)
    (hleaf0 : (W.filter (fun w => R w (E (none,false)))).card≤6)
    (hleaf1 : (W.filter (fun w => R w (E (some j,false)))).card≤6) : False := by
  let S : Finset Vert := {(none,false),(some j,false),(none,true)}
  let J : Fin 5 ↪ Fin 6 := ⟨j.succAbove, j.succAbove_right_injective⟩
  have hJ (i : Fin 5) : J i≠j := j.succAbove_ne i
  let cap : Vert → ℕ := fun p => if p.2 then 7 else 6
  have hcard : S.card+5=8 := by simp [S,Finset.card_insert_of_notMem,Finset.card_pair]
  have hsum : (∑ a ∈ S, cap a)<20 := by
    simp [S,cap,Finset.sum_insert]
  apply R39MuIndexedCore.exclude_core R _ E edge sym irr tri h9 5 J S W wOut h20 hcard _ _ _ _ _ cap _ hsum
  · intro i b
    simp [S,Prod.mk.injEq,hJ]
  · intro a ha b hb
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
      simp [Adj,Finset.mem_insert,Prod.mk.injEq]
  · intro a ha i b
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> cases b <;>
      simp [Adj,Finset.mem_insert,Prod.mk.injEq,hJ,Ne.symm (hJ i)]
  · intro i k b c hne
    have h : J i≠J k := fun q => hne (J.injective q)
    cases b <;> cases c <;> simp [Adj,Finset.mem_insert,Prod.mk.injEq,h,Ne.symm h]
  · intro i
    simp [Adj,Finset.mem_insert,Prod.mk.injEq]
  · intro a ha
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact hleaf0
    · exact hleaf1
    · exact hiso true

#print axioms actual_case_p3_left_no
end R39MuP3
