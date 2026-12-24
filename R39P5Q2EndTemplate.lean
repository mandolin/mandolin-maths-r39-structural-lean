module
public import R39P5Q2ShapeStrong
public import R39P5Q2TSupport
public import R39Q2AuxCount
public import R39Q2SupportCount
@[expose] public section

open scoped BigOperators Classical
namespace R39DoubleLedger
open R39P56Tags R39P56Support R39P56Root R39P56Singleton R39SelectedRoot
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_p5_q2_endpoint_template (u v : V) (C : ActualP5Capacity R u v)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8) (huv : R u v)
    (hcap : ∀ a b, a≠b → ¬R a b → (Finset.univ.filter (fun x => R a x ∧ R b x)).card≤3)
    (hQ : (qSet R u C.z v).card=2)
    (hD : 9≤(doubles R (left R u v) (resid R u C.z)).card) :
    let P := left R u v
    let Z := resid R u C.z
    let T := block R u C.z v
    ∃ r s p q m y d : V,
    r≠s ∧ p≠q ∧ qSet R u C.z v={r,s} ∧ tag R P r={p} ∧ tag R P s={q} ∧
      m∉targets R P Z ∧ y∈T ∧ tag R P y={m,p} ∧ d∈T ∧ tag R P d={p,q} ∧
      (q2Wings R u C.z v q).card=3 ∧ (q2Wings R u C.z v p).card≤1 ∧
      Disjoint (q2Wings R u C.z v p) (q2Wings R u C.z v q) ∧
      (q2LeafSupport R u C.z v m)∪(q2Wings R u C.z v p)=q2Leaves R u C.z v := by
  classical
  dsimp only
  let P := left R u v
  let Z := resid R u C.z
  let T := block R u C.z v
  let D := (doubles R P Z).card
  let H := ((auxDoubles R P Z).image (tag R P)).card
  let S := C.setup
  obtain ⟨r,s,p,q,m,nrs,npq,hq,tr,ts,hM,⟨y,hy,ty⟩,shape⟩ :=
    actual_p5_q2_shape_strong R u v C sym irr tri h8 huv hcap hQ
  let A := q2Wings R u C.z v p
  let B := q2Wings R u C.z v q
  let W := q2Leaves R u C.z v
  let L := q2LeafSupport R u C.z v m
  let M := (supportSet R P Z m).card
  have hR : r∈qSet R u C.z v := by simp [hq]
  have hS : s∈qSet R u C.z v := by simp [hq]
  have hm : m∉targets R P Z := (Finset.mem_sdiff.mp (show m∈P \ targets R P Z by rw [hM]; simp)).2
  have hT := (actual_single_root_T_exact R u C.z v C.roots.1 sym tri h8 huv C.roots.2.2.1).2
  have hW : W.card=4 := actual_p5_capacity_T_four R u v C
  have dA : Disjoint A L := actual_T_support_avoids_wings R u C.z v r p m y S hT hm hR tr hy ty
  have sp : HasDouble R P Z m p := ⟨y,(Finset.mem_filter.mp hy).1,ty⟩
  obtain ⟨sum,_,_,_,wz⟩ := actual_p5_capacity_parts R u v C sym irr tri h8 huv hcap
  have eqD : D=H+M := by
    change (doubles R P Z).card=_
    rw [sum,hM,Finset.sum_singleton,wz hQ,Nat.add_zero]
  have ca : A.card≤3 := actual_q2Wing_card_le_three R u C.z v r p S hR tr huv hcap
  have cb : B.card≤3 := actual_q2Wing_card_le_three R u C.z v s q S hS ts huv hcap
  have ci : (A∩B).card≤2 := actual_q2Wings_inter_le_two R u C.z v r s p q S hR hS tr ts npq
  have cdis (h : HasDouble R P Z p q) : Disjoint A B :=
    actual_q2Wings_disjoint_of_center_edge R u C.z v r s p q S hR hS tr ts npq h
  have subA : A⊆W := fun x hx => ((mem_q2Wings R u C.z v p x).mp hx).1
  have subB : B⊆W := fun x hx => ((mem_q2Wings R u C.z v q x).mp hx).1
  have subL : L⊆W := Finset.filter_subset _ _
  have al4 : A.card+L.card≤4 := by
    have H := Finset.card_le_card (Finset.union_subset subA subL)
    rwa [Finset.card_union_of_disjoint dA,hW] at H
  have ab4 (H : Disjoint A B) : A.card+B.card≤4 := by
    have HH := Finset.card_le_card (Finset.union_subset subA subB)
    rwa [Finset.card_union_of_disjoint H,hW] at HH
  have both (h : Disjoint B L) : (A∪B).card+L.card≤4 := by
    have HD : Disjoint (A∪B) L := Finset.disjoint_left.mpr (fun x hx hl =>
      (Finset.mem_union.mp hx).elim (fun H => Finset.disjoint_left.mp dA H hl)
        (fun H => Finset.disjoint_left.mp h H hl))
    have H := Finset.card_le_card (Finset.union_subset (Finset.union_subset subA subB) subL)
    rwa [Finset.card_union_of_disjoint HD,hW] at H
  have countA := actual_q2_aux_count_bound R u C.z v r s p q S hT hq tr ts
  have countL := actual_q2_support_count_bound R u C.z v r s p q m hq tr ts
  change H≤A.card+B.card+(if HasDouble R P Z p q then 1 else 0) at countA
  change M≤L.card+(if HasDouble R P Z m p then 1 else 0)+(if HasDouble R P Z m q then 1 else 0) at countL
  rw [if_pos sp] at countL
  change 9≤D at hD
  rcases shape with ⟨x,hx,tx⟩|⟨d,hd,td⟩
  · have sq : HasDouble R P Z m q := ⟨x,(Finset.mem_filter.mp hx).1,tx⟩
    have dB : Disjoint B L := actual_T_support_avoids_wings R u C.z v s q m x S hT hm hS ts hx tx
    have union := both dB
    rw [if_pos sq] at countL
    by_cases H : HasDouble R P Z p q
    · rw [if_pos H] at countA
      rw [Finset.card_union_of_disjoint (cdis H)] at union
      omega
    · rw [if_neg H] at countA
      have ledger := Finset.card_union_add_card_inter A B
      omega
  · have center : HasDouble R P Z p q := ⟨d,(Finset.mem_filter.mp hd).1,td⟩
    have dis := cdis center
    have ab := ab4 dis
    rw [if_pos center] at countA
    have nsq : ¬HasDouble R P Z m q := by
      intro sq
      have hB := (actual_q2_center_support_bounds R u C.z v s r q p m S hS hR ts tr npq.symm hm sq).2
        ⟨d,(Finset.mem_filter.mp hd).1,td.trans (Finset.pair_comm _ _)⟩ sp
      have union := both (Finset.disjoint_iff_inter_eq_empty.mpr hB)
      rw [Finset.card_union_of_disjoint dis] at union
      rw [if_pos sq] at countL
      omega
    rw [if_neg nsq] at countL
    have full : L∪A=W := by
      apply Finset.eq_of_subset_of_card_le (Finset.union_subset subL subA)
      rw [Finset.card_union_of_disjoint dA.symm,hW]
      omega
    have bb : B.card=3 := by omega
    have aa : A.card≤1 := by omega
    exact ⟨r,s,p,q,m,y,d,nrs,npq,hq,tr,ts,hm,hy,ty,hd,td,bb,aa,dis,full⟩

#print axioms actual_p5_q2_endpoint_template
end R39DoubleLedger

