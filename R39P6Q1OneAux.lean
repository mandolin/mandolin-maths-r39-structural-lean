module
public import R39Q1FullBoth
public import R39P6NumericBranches
@[expose] public section


namespace R39DoubleLedger
open R39P56Tags R39P56Support R39P56Root R39P56Singleton R39SelectedRoot
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_p6_q1_one_aux (u v : V) (C : ActualP6Capacity R u v)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (hcap : ∀ a b, a≠b → ¬R a b → (Finset.univ.filter (fun x => R a x ∧ R b x)).card≤3)
    (h36 : Fintype.card V=36) (huv : R u v)
    (h37 : 37≤R39P56RootEntry.edgeCount R (resid R u C.z))
    (r : V) (hq : qSet R u C.z v={r}) :
    let P := left R u v
    let Z := resid R u C.z
    let L := targets R P Z
    let h := ((auxDoubles R P Z).image (tag R P)).card
    let b := C.E (none,false)
    R39P56RootEntry.edgeCount R Z=37 ∧ (missingDoubles R P Z).card=1 ∧ supportSet R P Z b=L ∧
      h=1 ∧ ∃ a p, (a=C.E (some C.j,false) ∧ p=C.E (some C.k,false) ∨
        a=C.E (some C.k,false) ∧ p=C.E (some C.j,false)) ∧
        P \ L={a,b} ∧ tag R P r={p} ∧ (supportSet R P Z a).card=4 := by
  classical
  dsimp only
  let P := left R u v
  let Z := resid R u C.z
  let L := targets R P Z
  let h := ((auxDoubles R P Z).image (tag R P)).card
  let b := C.E (none,false)
  obtain ⟨_,hm,hW,fullB,a,p,hap,hM,tr,hSum⟩ :=
    actual_p6_q1_other_template R u v C sym irr tri h9 h8 hcap h36 huv h37 r hq
  change (supportSet R P Z a).card+h=5 at hSum
  have aL : a∉L := by
    have h : a∈P \ L := by rw [hM]; simp
    exact (Finset.mem_sdiff.mp h).2
  have bL : b∉L := by
    have h : b∈P \ L := by rw [hM]; simp [b]
    exact (Finset.mem_sdiff.mp h).2
  have hab : a≠b := by
    intro H
    rcases hap with ⟨hh,_⟩|⟨hh,_⟩
    · have E : (some C.j : R39LowClassification.Slot)=none := congrArg Prod.fst (C.E.injective (hh.symm.trans H))
      cases E
    · have E : (some C.k : R39LowClassification.Slot)=none := congrArg Prod.fst (C.E.injective (hh.symm.trans H))
      cases E
  have hT := (actual_single_root_T_exact R u C.z v C.roots.1 sym tri h8 huv C.roots.2.2.1).2
  have hle : h≤1 := actual_q1_full_support_aux_at_most_one R u C.z v r b p C.setup hT hq tr bL fullB
  have nzero : h≠0 := by
    intro hz
    have hq1 : (qSet R u C.z v).card=1 := by rw [hq,Finset.card_singleton]
    have par := (actual_p6_capacity_parts R u v C sym irr tri h8 huv hcap).2.1
    change L.card=4+(qSet R u C.z v).card at par
    have fullA : supportSet R P Z a=L := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    exact actual_p6_full_both_supports_impossible R u v C sym tri h8 huv hcap a b hab hM hW fullA fullB
  have h1 : h=1 := by omega
  have h4 : (supportSet R P Z a).card=4 := by omega
  exact ⟨hm,hW,fullB,h1,a,p,hap,hM,tr,h4⟩

#print axioms actual_p6_q1_one_aux
end R39DoubleLedger

