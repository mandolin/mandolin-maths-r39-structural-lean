module
public import R39MatchingActual
public import R39MatchingGeometry
public import R39Appendix
@[expose] public section


open scoped BigOperators
namespace R39MatchingClosure
open R39MatchingActual R39Appendix
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_seven_matching_no
    (u v : V) (e : Fin 7 × Bool ↪ V)
    (huv : u ≠ v) (heu : ∀ k, e k ≠ u) (hev : ∀ k, e k ≠ v)
    (h36 : Fintype.card V=36)
    (sym : ∀ a b, R a b ↔ R b a)
    (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i ≠ j ∧ R (f i) (f j))
    (h8 : ∀ x, (Finset.univ.filter (R x)).card = 8)
    (hroots : ∀ k : Fin 7 × Bool, (R (e k) u ↔ k.2 = false) ∧
      (R (e k) v ↔ k.2 = true))
    (hblack : ∀ w : Outside u v e, ¬R w.val u ∧ ¬R w.val v)
    (hcap : ∀ w : Outside u v e, ∀ a ∈ ({u,v} : Finset V),
      (Finset.univ.filter (fun z => R a z ∧ R w.val z)).card ≤ 3)
    (hmatch : ∀ k l : Fin 7 × Bool, R (e k) (e l) ↔ k.1 = l.1 ∧ k.2 ≠ l.2) :
    False := by
  let W := Outside u v e
  let outside : W ↪ V := ⟨Subtype.val, fun _ _ h => Subtype.ext h⟩
  let red : W → W → Prop := fun w z => R w.val z.val
  let s := tag R u v e
  let t : W → ℕ := fun w => (Finset.univ.filter (fun i => s w i ≠ none)).card
  haveI : LinearOrder W := by change LinearOrder {w : V // _}; infer_instance
  haveI : DecidableRel red := fun w z => inferInstanceAs (Decidable (R w.val z.val))
  have hm (i : Fin 7) : R (e (i,false)) (e (i,true)) :=
    (hmatch _ _).mpr ⟨rfl,by change false ≠ true; decide⟩
  have hmark (w : W) (i : Fin 7) (b : Bool) :
      s w i = some b ↔ R (outside w) (e (i,!b)) :=
    tag_marker R u v e sym tri hm w i b
  have hext (i : Fin 7) (b : Bool) :
      (Finset.univ.filter (fun w => s w i = some b)).card = 6 := by
    simp only [hmark]
    change (Finset.univ.filter (fun w : W => R w.val (e (i,!b)))).card = 6
    exact endpoint_external_six R u v e huv heu hev hroots sym hmatch h8 (i,!b)
  have hside (i : Fin 7) : R u (e (i,false)) ∧ R v (e (i,true)) :=
    ⟨(sym _ _).mp ((hroots (i,false)).1.mpr rfl),
     (sym _ _).mp ((hroots (i,true)).2.mpr rfl)⟩
  have hsides (w : W) (b : Bool) :
      (Finset.univ.filter (fun i => s w i = some b)).card ≤ 3 := by
    simp only [hmark]
    change (Finset.univ.filter (fun i : Fin 7 => R w.val (e (i,!b)))).card ≤ 3
    exact side_card_cap R u v e hside hcap w (!b)
  have hshared : ∀ w z : W, w ≠ z → ∀ f, Selector (s w) f → Selector (s z) f →
      red w z ∧ ∀ i, s w i=none ∨ s z i=none := by
    intro w z hn f hw hz
    apply actual_matching_choices_shared R outside e s sym irr tri h9 _ _ hmark w z hn f hw hz
    · intro i j b c hij h
      exact hij ((hmatch _ _).mp h).1
    · intro w i b
      exact w.property.2.2 i b
  have hW : Fintype.card W = 20 := outside_twenty u v e huv heu hev h36
  have hdeg (w : W) : (Finset.univ.filter (red w)).card + t w = 8 := by
    convert actual_outside_degree R u v e huv heu hev sym tri hm h8 hblack w using 2
    congr 1
    ext z
    simp [red]
  apply actual_seven_bit_matching_impossible s red (fun w z => sym _ _) hW t (fun _ => rfl)
  · intro w
    refine ⟨?_,R39MatchingGeometry.hit_upper_of_two_sides s w (hsides w true) (hsides w false)⟩
    exact R39MatchingGeometry.hit_at_least_three s red w
      (fun z hn ⟨f,hw,hz⟩ => (hshared w z hn.symm f hw hz).1)
      (fun i b => (hext i b).le) hW (irr _) (hdeg w)
  · exact R39MatchingGeometry.hit_sum_exact s hext
  · intro w hw
    have h := hdeg w
    omega
  · exact fun x y z => tri _ _ _
  · exact hshared

#print axioms actual_seven_matching_no
end R39MatchingClosure
