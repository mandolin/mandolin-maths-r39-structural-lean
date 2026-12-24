module
public import R39Q1WingCount
public import R39P6NumericBranches
@[expose] public section


open scoped BigOperators
namespace R39DoubleLedger
open R39P56Tags R39P56Support R39P56Root R39P56Singleton R39SelectedRoot
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_p6_q1_support_saturation (u v : V) (C : ActualP6Capacity R u v)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (hcap : ∀ a b, a≠b → ¬R a b → (Finset.univ.filter (fun x => R a x ∧ R b x)).card≤3)
    (h36 : Fintype.card V=36) (huv : R u v)
    (h37 : 37≤R39P56RootEntry.edgeCount R (resid R u C.z))
    (r a b p d : V) (hab : a≠b)
    (hq : qSet R u C.z v={r}) (tr : tag R (left R u v) r={p})
    (hM : left R u v \ targets R (left R u v) (resid R u C.z)={a,b})
    (hd : d∈block R u C.z v) (td : tag R (left R u v) d={a,p}) :
    let P := left R u v
    let Z := resid R u C.z
    let L := targets R P Z
    let h := ((auxDoubles R P Z).image (tag R P)).card
    (doubles R P Z).card=11 ∧ R39P56RootEntry.edgeCount R Z=37 ∧
      (missingDoubles R P Z).card=1 ∧ supportSet R P Z b=L ∧
      (supportSet R P Z a).card+h=5 := by
  classical
  dsimp only
  let P := left R u v
  let Z := resid R u C.z
  let L := targets R P Z
  let M := P \ L
  let A := supportSet R P Z a
  let B := supportSet R P Z b
  let h := ((auxDoubles R P Z).image (tag R P)).card
  let w := (missingDoubles R P Z).card
  let m := R39P56RootEntry.edgeCount R Z
  let D := (doubles R P Z).card
  have hq1 : (qSet R u C.z v).card=1 := by rw [hq,Finset.card_singleton]
  have pCount := actual_p6_capacity_parts R u v C sym irr tri h8 huv hcap
  dsimp only at pCount
  obtain ⟨part,cL,cM,cap,_⟩ := pCount
  change D=h+(∑ x∈M,(supportSet R P Z x).card)+w at part
  rw [hq1] at cL
  change L.card=5 at cL
  have h3 : h≤3 := (cap hq1).1
  have h2 : w≤2 := (cap hq1).2
  have ha : a∉L := by
    have H : a∈M := by rw [show M={a,b} from hM]; simp
    exact (Finset.mem_sdiff.mp H).2
  have hT := (actual_single_root_T_exact R u C.z v C.roots.1 sym tri h8 huv C.roots.2.2.1).2
  have hAh : A.card+h≤L.card := actual_support_plus_aux_le_targets R u C.z v r a p d C.setup hT hq tr hd td ha
  have hB : B⊆L := Finset.filter_subset _ _
  have hbc := Finset.card_le_card hB
  have hSum : (∑ x∈M,(supportSet R P Z x).card)=A.card+B.card := by
    rw [show M={a,b} from hM,Finset.sum_pair hab]
  have part' : D=h+A.card+B.card+w := by rw [part,hSum]; omega
  have hD : D=m-26 := by
    have h1 := (actual_equation7_qD R u C.z v C.roots.1 C.roots.2.1 sym irr tri h36 h8 h9
      huv C.roots.2.2.1 C.roots.2.2.2 hcap (actual_capacity_T_four R u v C)).2
    change D=m-24-2*(qSet R u C.z v).card at h1
    omega
  change 37≤m at h37
  have wn2 : w≠2 := by
    intro h2'
    have hdis : Disjoint A B := missing_pair_twice_support_disjoint R C.setup a b hab hM h2'
    have hu : A∪B⊆L := Finset.union_subset (Finset.filter_subset _ _) hB
    have huC := Finset.card_le_card hu
    rw [Finset.card_union_of_disjoint hdis] at huC
    omega
  have hBeq : B=L := Finset.eq_of_subset_of_card_le hB (by omega)
  change D=11 ∧ m=37 ∧ w=1 ∧ B=L ∧ A.card+h=5
  exact ⟨by omega,by omega,by omega,hBeq,by omega⟩

#print axioms actual_p6_q1_support_saturation
end R39DoubleLedger

