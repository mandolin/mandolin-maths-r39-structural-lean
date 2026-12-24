module
public import R39P6Q1SupportSaturation
@[expose] public section


open scoped BigOperators
namespace R39DoubleLedger
open R39P56Tags R39P56Support R39P56Root R39P56Singleton R39SelectedRoot
open R39StarTop R39LowClassification
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_p6_q1_other_template (u v : V) (C : ActualP6Capacity R u v)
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
    (doubles R P Z).card=11 ∧ R39P56RootEntry.edgeCount R Z=37 ∧
      (missingDoubles R P Z).card=1 ∧ supportSet R P Z b=L ∧
      (∃ a p, (a=C.E (some C.j,false) ∧ p=C.E (some C.k,false) ∨
        a=C.E (some C.k,false) ∧ p=C.E (some C.j,false)) ∧
        P \ L={a,b} ∧ tag R P r={p} ∧ (supportSet R P Z a).card+h=5) := by
  classical
  dsimp only
  let P := left R u v
  let Z := resid R u C.z
  let L := targets R P Z
  let b := C.E (none,false)
  have rq : r∈qSet R u C.z v := by rw [hq]; simp
  have hq1 : (qSet R u C.z v).card=1 := by rw [hq,Finset.card_singleton]
  have Cap := actual_p6_capacity_parts R u v C sym irr tri h8 huv hcap
  dsimp only at Cap
  have MC := Cap.2.2.1
  rw [hq1] at MC
  change (P \ L).card=2 at MC
  have hh (s : Slot) (hs : s=none ∨ s=some C.j ∨ s=some C.k)
      (hn : tag R P r≠{C.E (s,false)}) :
      C.E (s,false)∉L := by
    intro H
    obtain ⟨_,x,hx,tx⟩ := Finset.mem_filter.mp H
    have xt : (tag R P x).card=1 := by simp [tx]
    by_cases hvx : R v x
    · obtain ⟨i,rfl⟩ := (C.T x).mp (Finset.mem_filter.mpr ⟨hx,hvx⟩)
      by_cases hJ : i=C.j
      · subst i
        change (tag R (side R u v) (C.E (some C.j,true))).card=1 at xt
        rw [C.double1,Finset.card_pair] at xt
        · omega
        · exact fun H => C.ids.1 (Option.some.inj (congrArg Prod.fst (C.E.injective H)))
      by_cases hK : i=C.k
      · subst i
        change (tag R (side R u v) (C.E (some C.k,true))).card=1 at xt
        rw [C.double2,Finset.card_pair] at xt
        · omega
        · exact fun H => C.ids.2.2 (Option.some.inj (congrArg Prod.fst (C.E.injective H)))
      have HE := (C.singles i hJ hK).symm.trans tx
      have el : (some i : Slot)=s := congrArg Prod.fst (C.E.injective (Finset.singleton_inj.mp HE))
      rcases hs with H|H|H
      · rw [H] at el; cases el
      · exact hJ (Option.some.inj (el.trans H))
      · exact hK (Option.some.inj (el.trans H))
    · have Hq : x∈qSet R u C.z v := Finset.mem_filter.mpr ⟨hx,hvx,xt⟩
      rw [hq] at Hq
      rw [Finset.mem_singleton.mp Hq] at tx
      exact hn tx
  have H (aS pS : Fin 6)
      (hcase : (aS=C.j ∧ pS=C.k) ∨ (aS=C.k ∧ pS=C.j))
      (tr : tag R P r={C.E (some pS,false)}) :
      ∃ a p, (a=C.E (some C.j,false) ∧ p=C.E (some C.k,false) ∨
        a=C.E (some C.k,false) ∧ p=C.E (some C.j,false)) ∧
        P \ L={a,b} ∧ tag R P r={p} ∧
        (doubles R P Z).card=11 ∧ R39P56RootEntry.edgeCount R Z=37 ∧
        (missingDoubles R P Z).card=1 ∧ supportSet R P Z b=L ∧
        (supportSet R P Z a).card+((auxDoubles R P Z).image (tag R P)).card=5 := by
    let a := C.E (some aS,false)
    let p := C.E (some pS,false)
    have an : aS≠pS := by
      rcases hcase with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact C.ids.2.2
      · exact C.ids.2.2.symm
    have hna : tag R P r≠{a} := fun H => an ((Option.some.inj
      (congrArg Prod.fst (C.E.injective (Finset.singleton_inj.mp (tr.symm.trans H))))).symm)
    have hnb : tag R P r≠{b} := by
      intro H
      have el : (some pS : Slot)=none := congrArg Prod.fst (C.E.injective (Finset.singleton_inj.mp (tr.symm.trans H)))
      cases el
    have aL : a∉L := hh (some aS) (hcase.elim (fun h => Or.inr (Or.inl (congrArg some h.1)))
      (fun h => Or.inr (Or.inr (congrArg some h.1)))) hna
    have bL : b∉L := hh none (Or.inl rfl) hnb
    have ab : a≠b := by
      intro H
      have E : (some aS : Slot)=none := congrArg Prod.fst (C.E.injective H)
      cases E
    have MM : P \ L={a,b} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with h|h
        · subst x; exact Finset.mem_sdiff.mpr ⟨(C.left _).mpr ⟨some aS,rfl⟩,aL⟩
        · subst x; exact Finset.mem_sdiff.mpr ⟨(C.left _).mpr ⟨none,rfl⟩,bL⟩
      · rw [Finset.card_pair ab,MC]
    have td : tag R P (C.E (some C.k,true))={a,p} := by
      rcases hcase with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact C.double2
      · exact C.double2.trans (Finset.pair_comm _ _)
    have Sat := actual_p6_q1_support_saturation R u v C sym irr tri h9 h8 hcap h36 huv h37
      r a b p (C.E (some C.k,true)) ab hq tr MM ((C.T _).mpr ⟨C.k,rfl⟩) td
    exact ⟨a,p,hcase.elim (fun h => Or.inl ⟨congrArg (fun x : Fin 6 => C.E (some x,false)) h.1,
      congrArg (fun x : Fin 6 => C.E (some x,false)) h.2⟩) (fun h => Or.inr ⟨
      congrArg (fun x : Fin 6 => C.E (some x,false)) h.1,congrArg (fun x : Fin 6 => C.E (some x,false)) h.2⟩),
      MM,tr,Sat⟩
  have J := actual_p6_q_targets R u v C rq
  obtain ⟨a,p,hap,hM,ht,hd,hm,hw,hS,hs⟩ :
      ∃ a p, (a=C.E (some C.j,false) ∧ p=C.E (some C.k,false) ∨
        a=C.E (some C.k,false) ∧ p=C.E (some C.j,false)) ∧
        P \ L={a,b} ∧ tag R P r={p} ∧
        (doubles R P Z).card=11 ∧ R39P56RootEntry.edgeCount R Z=37 ∧
        (missingDoubles R P Z).card=1 ∧ supportSet R P Z b=L ∧
        (supportSet R P Z a).card+((auxDoubles R P Z).image (tag R P)).card=5 := by
    rcases J with J|J|J
    · exact H C.k C.j (Or.inr ⟨rfl,rfl⟩) J
    · exact H C.j C.k (Or.inl ⟨rfl,rfl⟩) J
    · exact (actual_p6_q1_t_impossible R u v C sym irr tri h9 h8 hcap h36 huv h37 r hq J).elim
  exact ⟨hd,hm,hw,hS,a,p,hap,hM,ht,hs⟩

#print axioms actual_p6_q1_other_template
end R39DoubleLedger

