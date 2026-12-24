module
public import R39P6Q1ActualTemplate
public import R39Q1AuxAtMostOne
@[expose] public section


namespace R39DoubleLedger
open R39P56Tags R39P56Support R39P56Root R39P56Singleton R39P56Bind R39SelectedRoot
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_shared_support_red {P Z : Finset V} {beta : V}
    (S : Setup R P Z beta) (x w p a b : V)
    (hx : x∈Z) (hw : w∈Z) (hpa : p≠a) (hpb : p≠b) (hab : a≠b)
    (tx : tag R P x={p}) (tw : tag R P w={a,b})
    (sa : HasDouble R P Z a p) (sb : HasDouble R P Z b p) : R x w := by
  classical
  by_contra H
  let T : Finset V := {x,w}
  have hT (r : V) (hr : r∈T) (s : V) (hs : s∈T) : ¬R r s := by
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hr hs
    rcases hr with h|h <;> subst r <;> rcases hs with h|h <;> subst s
    · exact S.irr _
    · exact H
    · exact fun g => H ((S.sym _ _).mp g)
    · exact S.irr _
  exact T_missing_double_support_disjoint R S T hT x w p a b hx hw
    (by simp [T]) (by simp [T]) hpa hpb hab tx tw ⟨sa,sb⟩

theorem actual_p6_full_both_supports_impossible (u v : V) (C : ActualP6Capacity R u v)
    (sym : ∀ a b, R a b ↔ R b a) (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8) (huv : R u v)
    (hcap : ∀ a b, a≠b → ¬R a b →
      (Finset.univ.filter (fun x => R a x ∧ R b x)).card≤3)
    (a b : V) (hab : a≠b)
    (hM : left R u v \ targets R (left R u v) (resid R u C.z)={a,b})
    (w1 : (missingDoubles R (left R u v) (resid R u C.z)).card=1)
    (fa : supportSet R (left R u v) (resid R u C.z) a=targets R (left R u v) (resid R u C.z))
    (fb : supportSet R (left R u v) (resid R u C.z) b=targets R (left R u v) (resid R u C.z)) :
    False := by
  classical
  let P := left R u v
  let Z := resid R u C.z
  let L := targets R P Z
  let T := block R u C.z v
  let X := T.filter (fun x => (tag R P x).card=1)
  have hX : X.card=4 := actual_capacity_T_four R u v C
  have aL : a∉L := by
    have h : a∈P \ L := by rw [hM]; simp
    exact (Finset.mem_sdiff.mp h).2
  have bL : b∉L := by
    have h : b∈P \ L := by rw [hM]; simp
    exact (Finset.mem_sdiff.mp h).2
  change (missingDoubles R P Z).card=1 at w1
  obtain ⟨w,hW⟩ := Finset.card_pos.mp (show 0<(missingDoubles R P Z).card by omega)
  have hWZ := (Finset.mem_filter.mp (Finset.mem_filter.mp hW).1).1
  have tw := missing_tag_fixed_of_pair R a b hab hM w hW
  have hits (x : V) (hx : x∈X) : R w x := by
    obtain ⟨hxT,hx1⟩ := Finset.mem_filter.mp hx
    have hxZ := (Finset.mem_filter.mp hxT).1
    obtain ⟨p,tp⟩ := Finset.card_eq_one.mp hx1
    have pP : p∈P := (Finset.mem_filter.mp (show p∈tag R P x by rw [tp]; simp)).1
    have pL : p∈targets R P Z := Finset.mem_filter.mpr ⟨pP,x,hxZ,tp⟩
    have pa : p≠a := fun H => aL (H ▸ pL)
    have pb : p≠b := fun H => bL (H ▸ pL)
    have sa : p∈supportSet R P Z a := fa.symm ▸ pL
    have sb : p∈supportSet R P Z b := fb.symm ▸ pL
    exact (sym _ _).mp (actual_shared_support_red R C.setup x w p a b hxZ hWZ pa pb hab tp tw
      (Finset.mem_filter.mp sa).2 (Finset.mem_filter.mp sb).2)
  have TBlack := (actual_single_root_T_exact R u C.z v C.roots.1 sym tri h8 huv C.roots.2.2.1).2
  have wNT : w∉T := by
    intro wt
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<X.card from by omega)
    exact TBlack w wt x (Finset.mem_filter.mp hx).1 (hits _ hx)
  have cap := R39P5Middle.actual_U_T_hits_le_three R u C.z v w huv hWZ wNT hcap
  have hle : X.card≤((block R u C.z v).filter (R w)).card := Finset.card_le_card
    (fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,hits x hx⟩)
  omega

#print axioms actual_p6_full_both_supports_impossible
end R39DoubleLedger

