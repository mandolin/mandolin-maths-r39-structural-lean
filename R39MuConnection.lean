module
public import R39MuMaster
@[expose] public section


namespace R39MuConnection
open R39RootActual R39RootBudget R39CrossActual R39Skeleton
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actualSkeleton_eq_cross (r : V) (p : RootRed R r)
    (tri : ∀ a b c, R a b → R b c → ¬R c a) :
    actualSkeleton R r p =
    ((((Finset.univ.filter (R r)).erase p.val) ×ˢ
      ((Finset.univ.filter (R p.val)).erase r)).filter (fun k => R k.1 k.2)).card := by
  classical
  let A := (Finset.univ.filter (R r)).erase p.val
  let B := (Finset.univ.filter (R p.val)).erase r
  let F := Finset.univ.filter (IsBlackFrom R r)
  let f (q : V) := (A.filter (fun x => R x q)).card
  have hB : F.filter (R p.val)=B := by
    ext x
    simp only [F,B,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,IsBlackFrom]
    exact ⟨fun ⟨⟨hn,_⟩,hp⟩ => ⟨hn,hp⟩,
      fun ⟨hn,hp⟩ => ⟨⟨hn,tri r p.val x p.property hp⟩,hp⟩⟩
  have hi (q : RootBlack R r) : ((redTargets R r q).erase p.val).card = f q.val := by
    congr 1
    ext y
    simp [redTargets,rootRed,A,and_assoc]
  unfold actualSkeleton
  simp only [hi]
  have hs := Finset.sum_subtype (p := IsBlackFrom R r)
    (F := inferInstanceAs (Fintype (RootBlack R r))) F (by simp [F])
    (fun y => if R p.val y then f y else 0)
  rw [← Finset.sum_filter, ← Finset.sum_filter] at hs
  change (∑ y ∈ F.filter (R p.val),f y) =
    (∑ q ∈ privateColumns R r p, f q.val) at hs
  rw [←hs,hB]
  change (∑ y ∈ B, f y) = ((A ×ˢ B).filter (fun k => R k.1 k.2)).card
  simp only [f,Finset.card_filter,Finset.sum_product_right]

theorem actualSkeleton_mu_ge_eight (r : V) (p : RootRed R r)
    (h36 : Fintype.card V=36)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (h8 : ∀ x, (Finset.univ.filter (R x)).card = 8)
    (hcap : ∀ x y, x≠y → ¬R x y →
      (Finset.univ.filter (fun z => R x z ∧ R y z)).card≤3) :
    8 ≤ actualSkeleton R r p := by
  rw [actualSkeleton_eq_cross R r p tri]
  exact R39MuMaster.actual_mu_at_least_eight R r p.val h36 p.property sym irr tri h9 h8 hcap

#print axioms actualSkeleton_eq_cross
#print axioms actualSkeleton_mu_ge_eight
end R39MuConnection
