module
public import R39P5Q1FullBoth
public import R39P5PathTargets
public import R39P6Q1MissingT
@[expose] public section

open scoped BigOperators
namespace R39DoubleLedger
open R39P56Tags R39P56Support R39P56Root R39P56Singleton R39SelectedRoot R39StarTop
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_p5_q1_case (u v : V) (C : ActualP5Capacity R u v)
    (sym : ∀ a b, R a b ↔ R b a) (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (irr : ∀ a, ¬R a a) (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (huv : R u v) (hcap : ∀ a b, a≠b → ¬R a b → (Finset.univ.filter (fun x => R a x ∧ R b x)).card≤3)
    (r p a b : V) (hab : a≠b) (hq : qSet R u C.z v={r}) (tr : tag R (left R u v) r={p})
    (hM : left R u v \ targets R (left R u v) (resid R u C.z)={a,b})
    (hD : 11≤(doubles R (left R u v) (resid R u C.z)).card)
    (shape : (∃ w∈block R u C.z v, tag R (left R u v) w={a,b}) ∨
      ((∃ w∈block R u C.z v, tag R (left R u v) w={a,p}) ∧
       ∃ w∈block R u C.z v, tag R (left R u v) w={b,p})) : False := by
  classical
  let P := left R u v
  let Z := resid R u C.z
  let T := block R u C.z v
  let L := targets R P Z
  let S := C.setup
  let h := ((auxDoubles R P Z).image (tag R P)).card
  let w := (missingDoubles R P Z).card
  let D := (doubles R P Z).card
  let A := supportSet R P Z a
  let B := supportSet R P Z b
  have ht := (actual_single_root_T_exact R u C.z v C.roots.1 sym tri h8 huv C.roots.2.2.1).2
  have aq : a∉L := (Finset.mem_sdiff.mp (show a∈P \ L by rw [hM]; simp)).2
  have bq : b∉L := (Finset.mem_sdiff.mp (show b∈P \ L by rw [hM]; simp)).2
  have q1 : (qSet R u C.z v).card=1 := by simp [hq]
  obtain ⟨part,cL,_,cap,_⟩ := actual_p5_capacity_parts R u v C sym irr tri h8 huv hcap
  change D=h+(∑ a∈P \ L,(supportSet R P Z a).card)+w at part
  rw [hM,Finset.sum_pair hab] at part
  change D=h+(A.card+B.card)+w at part
  rw [q1] at cL
  change L.card=5 at cL
  have hAux : h≤3 := (cap q1).1
  have hW : w≤2 := (cap q1).2
  have subA : A⊆L := Finset.filter_subset _ _
  have subB : B⊆L := Finset.filter_subset _ _
  change 11≤D at hD
  rcases shape with ⟨x,hx,tx⟩|⟨⟨x,hx,tx⟩,⟨y,hy,ty⟩⟩
  · have hi := support_inter_T_bound R u C.z v r a b p x S ht hq tr hab aq bq hx tx
    have hI : (A∩B).card≤1 := by
      have H := Finset.card_le_card hi
      simpa [A,B] using H
    have wpos : 1≤w := by
      have H : x∈missingDoubles R P Z := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,?_⟩,?_⟩
        · rw [tx,Finset.card_pair hab]
        · rintro ⟨c,hc,hc'⟩
          rw [tx,Finset.mem_insert,Finset.mem_singleton] at hc'
          exact hc'.elim (fun h => aq (h ▸ hc)) (fun h => bq (h ▸ hc))
      exact Finset.card_pos.mpr ⟨x,H⟩
    have ledger := Finset.card_union_add_card_inter A B
    have ab := Finset.card_le_card (Finset.union_subset subA subB)
    by_cases W : w=2
    · have dis : Disjoint A B := missing_pair_twice_support_disjoint R S a b hab hM W
      have ze : (A∩B).card=0 := by rw [Finset.disjoint_iff_inter_eq_empty.mp dis,Finset.card_empty]
      omega
    · omega
  · have H₁ : A.card+h≤5 := by
      have H := actual_support_plus_aux_le_targets R u C.z v r a p x S ht hq tr hx tx aq
      change A.card+h≤L.card at H
      omega
    have H₂ : B.card+h≤5 := by
      have H := actual_support_plus_aux_le_targets R u C.z v r b p y S ht hq tr hy ty bq
      change B.card+h≤L.card at H
      omega
    have pL : p∈L := by
      have rQ : r∈qSet R u C.z v := by simp [hq]
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (show p∈tag R P r from tr.symm ▸ Finset.mem_singleton_self _)).1,
        r,(Finset.mem_filter.mp rQ).1,tr⟩
    have pA : p∈A := Finset.mem_filter.mpr ⟨pL,x,(Finset.mem_filter.mp hx).1,tx⟩
    have pB : p∈B := Finset.mem_filter.mpr ⟨pL,y,(Finset.mem_filter.mp hy).1,ty⟩
    have nw : w≠2 := fun W =>
      Finset.disjoint_left.mp (missing_pair_twice_support_disjoint R S a b hab hM W) pA pB
    have ac : A.card=5 := by omega
    have bc : B.card=5 := by omega
    have aeq : A=L := Finset.eq_of_subset_of_card_le subA (by omega)
    have beq : B=L := Finset.eq_of_subset_of_card_le subB (by omega)
    exact actual_p5_full_both_supports_impossible R u v C sym tri h8 huv hcap a b hab hM
      (by change w=1; omega) aeq
      beq

#print axioms actual_p5_q1_case
end R39DoubleLedger


