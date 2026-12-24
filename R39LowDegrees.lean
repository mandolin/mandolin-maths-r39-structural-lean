module
public import R39MatchingActual
@[expose] public section

namespace R39LowDegrees
open R39MatchingActual
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_endpoint_degree_split (u v : V) (e : Fin 7 × Bool ↪ V)
    (huv : u ≠ v) (heu : ∀ k, e k ≠ u) (hev : ∀ k, e k ≠ v)
    (hroots : ∀ k : Fin 7 × Bool, (R (e k) u ↔ k.2 = false) ∧
      (R (e k) v ↔ k.2 = true))
    (h8 : ∀ x, (Finset.univ.filter (R x)).card = 8)
    (sym : ∀ a b, R a b ↔ R b a)
    (k : Fin 7 × Bool) :
    (Finset.univ.filter (fun w : Outside u v e => R w.val (e k))).card +
      (Finset.univ.filter (fun j : Fin 7 × Bool => R (e k) (e j))).card = 7 := by
  classical
  rcases k with ⟨i,b⟩
  have h := degree_partition R u v e huv heu hev (e (i,b))
  rw [h8] at h
  have he : (Finset.univ.filter (fun w : Outside u v e => R w.val (e (i,b)))) =
      (Finset.univ.filter (fun w : Outside u v e => R (e (i,b)) w.val)) := by
    ext w
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,sym w.val (e (i,b))]
  rw [he]
  have ⟨hU,hV⟩ := hroots (i,b)
  cases b
  · have h1 : R (e (i,false)) u := hU.mpr rfl
    have h2 : ¬R (e (i,false)) v := fun h => Bool.noConfusion (hV.mp h)
    simp only [if_pos h1,if_neg h2] at h
    omega
  · have h1 : ¬R (e (i,true)) u := fun h => Bool.noConfusion (hU.mp h)
    have h2 : R (e (i,true)) v := hV.mpr rfl
    simp only [if_neg h1,if_pos h2] at h
    omega

#print axioms actual_endpoint_degree_split
end R39LowDegrees
