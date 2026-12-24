module
public import R39Q2ActualTenDouble
@[expose] public section

namespace R39DoubleLedger
open scoped Classical
open R39P56Tags R39P56Support R39P56Root R39P56Singleton R39SelectedRoot
open R39LayerThree R39StarTop R39RootActual R39CrossActual R39RootBudget R39Skeleton
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_p6_q2_ten_doubles (u v : V) (C : ActualP6Capacity R u v)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (hcap : ∀ a b, a≠b → ¬R a b → (Finset.univ.filter (fun x => R a x ∧ R b x)).card≤3)
    (h36 : Fintype.card V=36) (huv : R u v)
    (hr : ∀ q : RootBlack R u, actualLabel R u q=1 ∨ actualLabel R u q=2 ∨ actualLabel R u q=3)
    (low : layerCard (actualLabel R u) 1≤3)
    (hq : (qSet R u C.z v).card=2) :
    let z : RootBlack R u := ⟨C.z,C.roots.1.symm,fun h => C.roots.2.1 ((sym _ _).mp h)⟩
    let P := left R u v
    let Z := resid R u C.z
    let W := q2Leaves R u C.z v
    (doubles R P Z).card=10 ∧ R39P56RootEntry.edgeCount R Z=38 ∧
    eps (inside R u) (actualLabel R u) z=1 ∧ layerEdges (inside R u) (actualLabel R u) 3 z=0 ∧
    ∃ r s p q b : V, r≠s ∧ p≠q ∧ qSet R u C.z v={r,s} ∧ tag R P r={p} ∧ tag R P s={q} ∧
      P \ targets R P Z={b} ∧
      R39ActualTenDouble.Template W (q2Wings R u C.z v p) (q2Wings R u C.z v q)
        (q2LeafSupport R u C.z v b) (decide (HasDouble R P Z p q))
        (decide (HasDouble R P Z b p)) (decide (HasDouble R P Z b q)) := by
  dsimp only
  let P := left R u v
  let Z := resid R u C.z
  let W := q2Leaves R u C.z v
  let z : RootBlack R u := ⟨C.z,C.roots.1.symm,fun h => C.roots.2.1 ((sym _ _).mp h)⟩
  let D := (doubles R P Z).card
  let M := R39P56RootEntry.edgeCount R Z
  let d1 := layerEdges (inside R u) (actualLabel R u) 1 z
  let d3 := layerEdges (inside R u) (actualLabel R u) 3 z
  let e := eps (inside R u) (actualLabel R u) z
  obtain ⟨r,s,nrs,hQ,hW,_,_,_⟩ := actual_p6_q2_roster R u v C hq
  have hR : r∈qSet R u C.z v := by rw [hQ]; simp
  have hS : s∈qSet R u C.z v := by rw [hQ]; simp
  obtain ⟨p,tp⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hR).2.2
  obtain ⟨q,tq⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2.2
  have S : Setup R P Z C.z := C.setup
  have npq : p≠q := by
    intro E
    subst q
    exact nrs (real_singleton_tag_injective R S r s p (Finset.mem_filter.mp hR).1 (Finset.mem_filter.mp hS).1 tp tq)
  have hT := (actual_single_root_T_exact R u C.z v C.roots.1 sym tri h8 huv C.roots.2.2.1).2
  obtain ⟨split,_,mc,_,zw⟩ := actual_p6_capacity_parts R u v C sym irr tri h8 huv hcap
  have miss : (P \ targets R P Z).card=1 := by change _=1; rw [mc,hq]
  obtain ⟨b,hB⟩ := Finset.card_eq_one.mp miss
  have hb : b∉targets R P Z := (Finset.mem_sdiff.mp (show b∈P \ targets R P Z by rw [hB]; simp)).2
  have eqD : D=((auxDoubles R P Z).image (tag R P)).card+(supportSet R P Z b).card := by
    change (doubles R P Z).card=_
    rw [split,hB,Finset.sum_singleton,zw hq,Nat.add_zero]
  let A := q2Wings R u C.z v p
  let B := q2Wings R u C.z v q
  let L := q2LeafSupport R u C.z v b
  let rs := decide (HasDouble R P Z p q)
  let sr := decide (HasDouble R P Z b p)
  let ss := decide (HasDouble R P Z b q)
  have eq1 : ∀ (h : Prop) [Decidable h], (if decide h then 1 else 0 : Nat)=(if h then 1 else 0) := by
    intro h _
    by_cases H : h <;> simp [H]
  have hAW : A⊆W := fun x hx => ((mem_q2Wings R u C.z v p x).mp hx).1
  have hBW : B⊆W := fun x hx => ((mem_q2Wings R u C.z v q x).mp hx).1
  have hLW : L⊆W := Finset.filter_subset _ _
  have hAB := actual_q2Wings_inter_le_two R u C.z v r s p q S hR hS tp tq npq
  have hdis (H : rs=true) : Disjoint A B :=
    actual_q2Wings_disjoint_of_center_edge R u C.z v r s p q S hR hS tp tq npq (of_decide_eq_true H)
  have leaf (H : sr=true) (K : ss=true) : Disjoint L (A∩B) :=
    actual_q2_both_supported_disjoint R u C.z v r s p q b S hR hS tp tq npq hb (of_decide_eq_true H) (of_decide_eq_true K)
  have andT (a b : Bool) : (a && b)=true → a=true ∧ b=true := by cases a <;> cases b <;> decide
  have hsa (H : sr=true) : (A∩L).card+(if rs && ss then 1 else 0)≤1 := by
    have m := actual_q2_center_support_bounds R u C.z v r s p q b S hR hS tp tq npq hb (of_decide_eq_true H)
    by_cases hh : rs && ss
    · have Hs := andT _ _ hh
      have HE : A∩L=∅ := m.2 (of_decide_eq_true Hs.1) (of_decide_eq_true Hs.2)
      simp [hh,HE]
    · simpa [hh] using m.1
  have hsb (H : ss=true) : (B∩L).card+(if rs && sr then 1 else 0)≤1 := by
    have m := actual_q2_center_support_bounds R u C.z v s r q p b S hS hR tq tp npq.symm hb (of_decide_eq_true H)
    by_cases hh : rs && sr
    · have Hs := andT _ _ hh
      obtain ⟨x,hxz,tx⟩ := of_decide_eq_true (p:=HasDouble R P Z p q) Hs.1
      have HE : B∩L=∅ := m.2 ⟨x,hxz,tx.trans (Finset.pair_comm _ _)⟩ (of_decide_eq_true Hs.2)
      simp [hh,HE]
    · simpa [hh] using m.1
  have numeric := R39ActualTenDouble.actual_six_single_ten_double W A B L rs sr ss hW hAW hBW hLW
    (actual_q2Wing_card_le_three R u C.z v r p S hR tp huv hcap)
    (actual_q2Wing_card_le_three R u C.z v s q S hS tq huv hcap) hAB hdis hsa hsb leaf
  have bound : D≤R39ActualTenDouble.D A B L rs sr ss := by
    have ap := actual_q2_aux_count_bound R u C.z v r s p q S hT hQ tp tq
    have bp := actual_q2_support_count_bound R u C.z v r s p q b hQ tp tq
    dsimp only at ap bp
    change ((auxDoubles R P Z).image (tag R P)).card≤ A.card+B.card+(if HasDouble R P Z p q then 1 else 0) at ap
    change (supportSet R P Z b).card≤ L.card+(if HasDouble R P Z b p then 1 else 0)+(if HasDouble R P Z b q then 1 else 0) at bp
    unfold R39ActualTenDouble.D rs sr ss
    rw [eq1,eq1,eq1,eqD]
    omega
  have led := actual_p6_ledger R u v C sym irr tri h9 h8 hcap h36 huv hr
  rw [hq] at led
  change layerCard (actualLabel R u) 1=1+d1+2 ∧ D=M-24-2*2 ∧ M+d1=38+d3 ∧ (M:ℤ)=37+e at led
  obtain ⟨hh1,hh2,hh3,hh4⟩ := led
  have d10 : D=10 := by have H := numeric.1; omega
  have tt : R39ActualTenDouble.D A B L rs sr ss=10 := by have H := numeric.1; omega
  change D=10 ∧ M=38 ∧ e=1 ∧ d3=0 ∧ _
  exact ⟨d10,by omega,by omega,by omega,r,s,p,q,b,nrs,npq,hQ,tp,tq,hB,numeric.2 tt⟩

#print axioms actual_p6_q2_ten_doubles
end R39DoubleLedger


