module
public import R39Q1SupportInter
public import R39P6NumericBranches
@[expose] public section


open scoped BigOperators
namespace R39DoubleLedger
open R39P56Root R39P56Support R39P56Singleton R39P56Tags R39SelectedRoot R39StarTop R39LowClassification
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_p6_q1_t_impossible (u v : V) (C : ActualP6Capacity R u v)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (hcap : ∀ a b, a≠b → ¬R a b → (Finset.univ.filter (fun x => R a x ∧ R b x)).card≤3)
    (h36 : Fintype.card V=36) (huv : R u v)
    (h37 : 37≤R39P56RootEntry.edgeCount R (resid R u C.z))
    (r : V) (hq : qSet R u C.z v={r}) (tr : tag R (left R u v) r={C.E (none,false)}) :
    False := by
  classical
  let P := left R u v
  let Z := resid R u C.z
  let L := targets R P Z
  let M := P \ L
  let a := C.E (some C.j,false)
  let b := C.E (some C.k,false)
  let p := C.E (none,false)
  let S := C.setup
  let h := ((auxDoubles R P Z).image (tag R P)).card
  let w := (missingDoubles R P Z).card
  let m := R39P56RootEntry.edgeCount R Z
  have hq1 : (qSet R u C.z v).card=1 := by rw [hq,Finset.card_singleton]
  have E := actual_p6_capacity_parts R u v C sym irr tri h8 huv hcap
  dsimp only at E
  obtain ⟨part,cL,cM,cap,_⟩ := E
  change (doubles R P Z).card=h+(∑ a∈M,(supportSet R P Z a).card)+w at part
  rw [hq1] at cL cM
  change L.card=5 at cL
  change M.card=2 at cM
  have h3 : h≤3 := (cap hq1).1
  have h2 : w≤2 := (cap hq1).2
  have hab : a≠b := fun H => C.ids.2.2 (Option.some.inj (congrArg Prod.fst (C.E.injective H)))
  have missing (k : Fin 6) (hk : k=C.j ∨ k=C.k) : C.E (some k,false)∉L := by
    intro H
    obtain ⟨_,x,hx,tx⟩ := Finset.mem_filter.mp H
    have hx1 : (tag R P x).card=1 := by simp [tx]
    by_cases hxt : R v x
    · obtain ⟨l,rfl⟩ := (C.T x).mp (Finset.mem_filter.mpr ⟨hx,hxt⟩)
      by_cases hj : l=C.j
      · subst l
        change (tag R (side R u v) (C.E (some C.j,true))).card=1 at hx1
        have H := C.double1
        rw [H,Finset.card_pair] at hx1
        · omega
        · exact fun h => C.ids.1 (Option.some.inj (congrArg Prod.fst (C.E.injective h)))
      by_cases hkk : l=C.k
      · subst l
        change (tag R (side R u v) (C.E (some C.k,true))).card=1 at hx1
        rw [C.double2,Finset.card_pair hab] at hx1
        omega
      have hEq := Finset.singleton_inj.mp (tx.symm.trans (C.singles l hj hkk))
      have hkEq : k=l := Option.some.inj (congrArg Prod.fst (C.E.injective hEq))
      subst k
      exact hk.elim hj hkk
    · have hqMem : x∈qSet R u C.z v := Finset.mem_filter.mpr ⟨hx,hxt,hx1⟩
      rw [hq] at hqMem
      have hxEq := Finset.mem_singleton.mp hqMem
      subst x
      have hh : (some k : Slot)=none := congrArg Prod.fst (C.E.injective (Finset.singleton_inj.mp (tx.symm.trans tr)))
      cases hh
  have ha := missing C.j (Or.inl rfl)
  have hb := missing C.k (Or.inr rfl)
  have haP : a∈P := (C.left _).mpr ⟨some C.j,rfl⟩
  have hbP : b∈P := (C.left _).mpr ⟨some C.k,rfl⟩
  have heq : M={a,b} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with hh|hh
      · subst x; exact Finset.mem_sdiff.mpr ⟨haP,ha⟩
      · subst x; exact Finset.mem_sdiff.mpr ⟨hbP,hb⟩
    · rw [Finset.card_pair hab,cM]
  have ht := (actual_single_root_T_exact R u C.z v C.roots.1 sym tri h8 huv C.roots.2.2.1).2
  have hTw : C.E (some C.k,true)∈block R u C.z v := (C.T _).mpr ⟨C.k,rfl⟩
  have hi := support_inter_T_bound R u C.z v r a b p _ S ht hq tr hab ha hb hTw C.double2
  let A := supportSet R P Z a
  let B := supportSet R P Z b
  have subL : A∪B⊆L := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hu := Finset.card_le_card subL
  have hI : (A∩B).card≤1 := by
    have H := Finset.card_le_card hi
    simpa [A,B] using H
  have hd : A.card+B.card=(A∪B).card+(A∩B).card :=
    (Finset.card_union_add_card_inter A B).symm
  have hSum : (∑ x∈M,(supportSet R P Z x).card)=A.card+B.card := by
    rw [heq,Finset.sum_pair hab]
  rw [hSum] at part
  have hW : 1≤w := by
    have H : C.E (some C.k,true)∈missingDoubles R P Z := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hTw).1,by change (tag R (side R u v) (C.E (some C.k,true))).card=2; rw [C.double2,Finset.card_pair hab]⟩,?_⟩
      rintro ⟨c,hc,hc'⟩
      change c∈tag R (side R u v) (C.E (some C.k,true)) at hc'
      rw [C.double2] at hc'
      simp only [Finset.mem_insert,Finset.mem_singleton] at hc'
      rcases hc' with h|h
      · exact ha (h ▸ hc)
      · exact hb (h ▸ hc)
    exact Finset.card_pos.mpr ⟨_,H⟩
  have hD : (doubles R P Z).card=m-26 := by
    have h1 := (actual_equation7_qD R u C.z v C.roots.1 C.roots.2.1 sym irr tri h36 h8 h9
      huv C.roots.2.2.1 C.roots.2.2.2 hcap (actual_capacity_T_four R u v C)).2
    change (doubles R P Z).card=m-24-2*(qSet R u C.z v).card at h1
    omega
  by_cases W : w=2
  · have dis : Disjoint A B := missing_pair_twice_support_disjoint R S a b hab heq W
    have zero : (A∩B).card=0 := by rw [Finset.disjoint_iff_inter_eq_empty.mp dis,Finset.card_empty]
    change 37≤m at h37
    omega
  · change 37≤m at h37
    omega

#print axioms actual_p6_q1_t_impossible
end R39DoubleLedger

