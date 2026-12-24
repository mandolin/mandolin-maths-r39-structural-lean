module
public import R39ActualLabels
public import Mathlib.Tactic.NormNum
@[expose] public section

namespace R39Skeleton
open scoped BigOperators
open R39RootActual R39RootBudget R39CrossActual
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

abbrev RootRed (r : V) := {p : V // R r p}

def privateColumns (r : V) (p : RootRed R r) : Finset (RootBlack R r) :=
  Finset.univ.filter (fun q => R p.val q.val)

def redTargets (r : V) (q : RootBlack R r) : Finset V :=
  (rootRed R r).filter (fun t => R t q.val)

def actualSkeleton (r : V) (p : RootRed R r) : ℕ :=
  ∑ q ∈ privateColumns R r p, ((redTargets R r q).erase p.val).card

theorem actual_privateColumns_card (r : V) (p : RootRed R r)
    (sym : ∀ a b, R a b ↔ R b a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (reg : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card=8) :
    (privateColumns R r p).card=7 := by
  let F := Finset.univ.filter (IsBlackFrom R r)
  let N := Finset.univ.filter (R p.val)
  have hN : N.card=8 := by
    change (Finset.univ.filter (R p.val)).card=8
    simpa only [sym p.val] using reg p.val
  have hi : insert r (F.filter (R p.val))=N := by
    ext y
    simp only [F,N,Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and,IsBlackFrom]
    constructor
    · rintro (rfl|⟨_,h⟩)
      · exact (sym _ _).mp p.property
      · exact h
    · intro hy
      by_cases h : y=r
      · exact Or.inl h
      · exact Or.inr ⟨⟨h,tri r p.val y p.property hy⟩,hy⟩
  have hnot : r∉F.filter (R p.val) := by simp [F,IsBlackFrom]
  have he : (F.filter (R p.val)).card+1=8 :=
    (Finset.card_insert_of_notMem hnot).symm.trans ((congrArg Finset.card hi).trans hN)
  have hF : ∀ y, y∈F ↔ IsBlackFrom R r y := by simp [F]
  have hS := Finset.sum_subtype (p := IsBlackFrom R r)
    (F := inferInstanceAs (Fintype (RootBlack R r))) F hF
    (fun y => if R p.val y then (1:ℕ) else 0)
  rw [← Finset.sum_filter,← Finset.sum_filter] at hS
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at hS
  change (F.filter (R p.val)).card=(privateColumns R r p).card at hS
  omega

theorem actual_skeleton_col_degree (r : V) (p : RootRed R r) (q : RootBlack R r)
    (hq : q∈privateColumns R r p) :
    ((redTargets R r q).erase p.val).card+1=actualLabel R r q := by
  have hpq : R p.val q.val := (Finset.mem_filter.mp hq).2
  apply Finset.card_erase_add_one
  simp [redTargets,rootRed,p.property,hpq]

def highCount (r : V) (p : RootRed R r) : ℕ :=
  ((privateColumns R r p).filter (fun q => actualLabel R r q=3)).card

def singleCount (r : V) (p : RootRed R r) : ℕ :=
  ((privateColumns R r p).filter (fun q => actualLabel R r q=1)).card

theorem actual_skeleton_formula (r : V) (p : RootRed R r)
    (sym : ∀ a b, R a b ↔ R b a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (reg : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card=8)
    (hr : ∀ q : RootBlack R r, actualLabel R r q=1 ∨
      actualLabel R r q=2 ∨ actualLabel R r q=3) :
    actualSkeleton R r p+singleCount R r p=7+highCount R r p := by
  let Q := privateColumns R r p
  have hp (q : RootBlack R r) (hq : q∈Q) :
      ((redTargets R r q).erase p.val).card+(if actualLabel R r q=1 then 1 else 0)=
        1+(if actualLabel R r q=3 then 1 else 0) := by
    have H := actual_skeleton_col_degree R r p q hq
    rcases hr q with h|h|h <;> rw [h] at H ⊢ <;> norm_num at H ⊢ <;> omega
  have H := Finset.sum_congr (rfl : Q=Q) hp
  simp_rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,
    Nat.nsmul_eq_mul,Nat.mul_one] at H
  change actualSkeleton R r p+singleCount R r p=Q.card+highCount R r p at H
  rwa [actual_privateColumns_card R r p sym tri reg] at H

#print axioms actual_privateColumns_card
#print axioms actual_skeleton_col_degree
#print axioms actual_skeleton_formula
end R39Skeleton

namespace R39Skeleton
open scoped BigOperators
open R39RootActual R39RootBudget R39CrossActual
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem neighboring_single_tags_unique (r : V) (p : RootRed R r)
    (sym : ∀ a b, R a b ↔ R b a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (reg : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card=8)
    (h9 : HasRedPair R 9)
    {x y : RootBlack R r}
    (hx : x∈privateColumns R r p) (hy : y∈privateColumns R r p)
    (hx1 : actualLabel R r x=1) (hy1 : actualLabel R r y=1) :
    x=y := by
  by_contra hne
  have hpx : R p.val x.val := (Finset.mem_filter.mp hx).2
  have hpy : R p.val y.val := (Finset.mem_filter.mp hy).2
  have hyx : ¬ R y.val x.val := by
    intro h
    exact tri p.val y.val x.val hpy h ((sym p.val x.val).mp hpx)
  let T := {t : V // R r t ∧ t≠p.val}
  have ht : Fintype.card (Fin 7) ≤ Fintype.card T := by
    dsimp [T]
    rw [Fintype.card_fin,Fintype.card_subtype]
    have he : Finset.univ.filter (fun t : V => R r t ∧ t≠p.val) = (rootRed R r).erase p.val := by
      ext t
      simp [rootRed,and_comm]
    rw [he]
    have hh : (rootRed R r).card=8 := by
      unfold rootRed
      simpa only [sym r] using reg r
    have H := Finset.card_erase_add_one (show p.val∈rootRed R r by simp [rootRed,p.property])
    omega
  have absent (z : RootBlack R r) (hz : z∈privateColumns R r p)
      (hz1 : actualLabel R r z=1) (t : T) : ¬ R t.val z.val := by
    intro h
    have hcard := actual_skeleton_col_degree R r p z hz
    rw [hz1] at hcard
    have he : (redTargets R r z).erase p.val=∅ := Finset.card_eq_zero.mp (by omega)
    have hm : t.val∈(redTargets R r z).erase p.val := by
      simp [redTargets,rootRed,t.property.1,t.property.2,h]
    rw [he] at hm
    exact Finset.notMem_empty _ hm
  let y' : {u : V // IsBlackFrom R x.val u} :=
    ⟨y.val,fun h => hne (Subtype.ext h.symm),hyx⟩
  let e : T ↪ {t : {u : V // IsBlackFrom R x.val u} //
      IsBlackFrom (fun a b => R a.val b.val) y' t} := by
    refine ⟨fun z => ⟨⟨z.val,?_,absent x hx hx1 z⟩,?_,absent y hy hy1 z⟩,?_⟩
    · intro h
      exact x.property.2 ((sym r x.val).mp (h ▸ z.property.1))
    · intro h
      have he : z.val=y.val := congrArg Subtype.val h
      exact y.property.2 ((sym r y.val).mp (he ▸ z.property.1))
    · intro _ _ h
      exact Subtype.ext (congrArg (fun z : {t : {u : V // IsBlackFrom R x.val u} //
        IsBlackFrom (fun a b => R a.val b.val) y' t} => z.val.val) h)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le ht
  obtain ⟨i,j,_,hr⟩ := common_black_no_independent7 R sym x.val y' h9 (f.trans e)
  exact tri r (f i).val (f j).val (f i).property.1 hr
    ((sym r (f j).val).mp (f j).property.1)

#print axioms neighboring_single_tags_unique
end R39Skeleton

namespace R39Skeleton
open scoped BigOperators
open R39RootActual R39RootBudget R39CrossActual
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_high_hit_total (r : V) :
    (∑ p : RootRed R r, highCount R r p)=3*layerCard (actualLabel R r) 3 := by
  have hrow (p : RootRed R r) :
      highCount R r p =
      ∑ q : RootBlack R r, if R p.val q.val ∧ actualLabel R r q=3 then (1:ℕ) else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
    simp [highCount,privateColumns,Finset.filter_filter]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  have hcol (q : RootBlack R r) :
      (∑ p : RootRed R r, if R p.val q.val ∧ actualLabel R r q=3 then (1:ℕ) else 0) =
        if actualLabel R r q=3 then 3 else 0 := by
    by_cases h : actualLabel R r q=3
    · simp only [h,and_true,if_true]
      have hs : ∀ y : V, y∈rootRed R r ↔ R r y := by simp [rootRed]
      have H := Finset.sum_subtype (p := R r) (F := inferInstanceAs (Fintype (RootRed R r)))
        (rootRed R r) hs (fun p : V => if R p q.val then (1:ℕ) else 0)
      rw [← Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at H
      exact H.symm.trans h
    · simp [h]
  simp_rw [hcol,← Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul]
  change layerCard (actualLabel R r) 3 * 3=_
  omega

theorem actual_b1_positive_from_mu_eight (r : V)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (reg : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card=8)
    (h36 : Fintype.card V=36)
    (hr : ∀ q : RootBlack R r, actualLabel R r q=1 ∨
      actualLabel R r q=2 ∨ actualLabel R r q=3)
    (hmu : ∀ p : RootRed R r, 8≤actualSkeleton R r p) :
    1≤layerCard (actualLabel R r) 1 := by
  let l := actualLabel R r
  have hr1 (p : RootRed R r) : 1≤highCount R r p := by
    have H := actual_skeleton_formula R r p sym tri reg hr
    have T := hmu p
    omega
  have hc : Fintype.card (RootRed R r)=8 := by
    change Fintype.card {p : V // R r p}=8
    rw [Fintype.card_subtype]
    simpa only [sym r] using reg r
  have Hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (RootRed R r))) (fun p _ => hr1 p)
  simp only [Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul,Nat.mul_one,hc,
    actual_high_hit_total] at Hsum
  have hcard27 := actual_root_black_card R r h36 (irr r) (reg r)
  have hlabels := actual_root_label_total R r sym irr tri reg
  have hp (q : RootBlack R r) : (1:ℕ)=
      (if l q=1 then 1 else 0)+(if l q=2 then 1 else 0)+(if l q=3 then 1 else 0) := by
    rcases hr q with h|h|h <;> simp [l,h]
  have hl (q : RootBlack R r) : l q=
      (if l q=1 then 1 else 0)+(if l q=2 then 2 else 0)+(if l q=3 then 3 else 0) := by
    rcases hr q with h|h|h <;> simp [l,h]
  have Hcard := Finset.sum_congr (rfl : (Finset.univ : Finset (RootBlack R r))=Finset.univ) (fun q _ => hp q)
  have Hlab := Finset.sum_congr (rfl : (Finset.univ : Finset (RootBlack R r))=Finset.univ) (fun q _ => hl q)
  simp_rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,
    Nat.mul_one,Finset.card_univ,hcard27] at Hcard
  simp_rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,
    Nat.mul_one] at Hlab
  change 27=layerCard l 1+layerCard l 2+layerCard l 3 at Hcard
  change (∑ x,actualLabel R r x)=layerCard l 1+layerCard l 2*2+layerCard l 3*3 at Hlab
  rw [hlabels] at Hlab
  change 8≤3*layerCard l 3 at Hsum
  change 1≤layerCard l 1
  omega

#print axioms actual_high_hit_total
#print axioms actual_b1_positive_from_mu_eight
end R39Skeleton

namespace R39Skeleton
open scoped BigOperators
open R39RootActual R39RootBudget R39CrossActual
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_hit_total (r : V) (j : ℕ) :
    (∑ p : RootRed R r, ((privateColumns R r p).filter (fun q => actualLabel R r q=j)).card)=j*layerCard (actualLabel R r) j := by
  have hrow (p : RootRed R r) :
      ((privateColumns R r p).filter (fun q => actualLabel R r q=j)).card =
      ∑ q : RootBlack R r, if R p.val q.val ∧ actualLabel R r q=j then (1:ℕ) else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
    simp [privateColumns,Finset.filter_filter]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  have hcol (q : RootBlack R r) :
      (∑ p : RootRed R r, if R p.val q.val ∧ actualLabel R r q=j then (1:ℕ) else 0) =
        if actualLabel R r q=j then j else 0 := by
    by_cases h : actualLabel R r q=j
    · simp only [h,and_true,if_true]
      have hs : ∀ y : V, y∈rootRed R r ↔ R r y := by simp [rootRed]
      have H := Finset.sum_subtype (p := R r) (F := inferInstanceAs (Fintype (RootRed R r)))
        (rootRed R r) hs (fun p : V => if R p q.val then (1:ℕ) else 0)
      rw [← Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at H
      exact H.symm.trans h
    · simp [h]
  simp_rw [hcol,← Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul]
  change layerCard (actualLabel R r) j * j=_
  exact Nat.mul_comm _ _


/-- A single low-label column is impossible once the actual eight-edge
skeleton has the overlap property of the P4/P5/P6 list. The conclusion
is about the same root and actual column sets. -/
theorem actual_b1_ne_one_from_two_column_overlap (r : V)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (reg : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card=8)
    (h36 : Fintype.card V=36)
    (hr : ∀ q : RootBlack R r, actualLabel R r q=1 ∨
      actualLabel R r q=2 ∨ actualLabel R r q=3)
    (hmu : ∀ p : RootRed R r, 8≤actualSkeleton R r p)
    (overlap : ∀ p : RootRed R r, actualSkeleton R r p=8 →
      ∀ q q' : RootBlack R r, q≠q' →
      q∈privateColumns R r p → q'∈privateColumns R r p →
      actualLabel R r q=3 → actualLabel R r q'=3 →
      ∃ t, t∈(redTargets R r q).erase p.val ∧ t∈(redTargets R r q').erase p.val) :
    layerCard (actualLabel R r) 1≠1 := by
  intro h1
  let l := actualLabel R r
  have hc27 := actual_root_black_card R r h36 (irr r) (reg r)
  have h56 := actual_root_label_total R r sym irr tri reg
  have hp (q : RootBlack R r) : (1:ℕ)=
      (if l q=1 then 1 else 0)+(if l q=2 then 1 else 0)+(if l q=3 then 1 else 0) := by
    rcases hr q with h|h|h <;> simp [l,h]
  have hl (q : RootBlack R r) : l q=
      (if l q=1 then 1 else 0)+(if l q=2 then 2 else 0)+(if l q=3 then 3 else 0) := by
    rcases hr q with h|h|h <;> simp [l,h]
  have Hcard := Finset.sum_congr (rfl : (Finset.univ : Finset (RootBlack R r))=Finset.univ) (fun q _ => hp q)
  have Hlab := Finset.sum_congr (rfl : (Finset.univ : Finset (RootBlack R r))=Finset.univ) (fun q _ => hl q)
  simp_rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,
    Nat.mul_one,Finset.card_univ,hc27] at Hcard
  simp_rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,
    Nat.mul_one] at Hlab
  change 27=layerCard l 1+layerCard l 2+layerCard l 3 at Hcard
  change (∑ x,actualLabel R r x)=layerCard l 1+layerCard l 2*2+layerCard l 3*3 at Hlab
  rw [h56] at Hlab
  change layerCard l 1=1 at h1
  have h3 : layerCard l 3=3 := by omega
  have ht9 : (∑ p : RootRed R r, highCount R r p)=9 := by
    rw [actual_high_hit_total,show layerCard (actualLabel R r) 3=3 from h3]
  have hs1 : (∑ p : RootRed R r, singleCount R r p)=1 := by
    change (∑ p : RootRed R r, ((privateColumns R r p).filter (fun q => actualLabel R r q=1)).card)=1
    rw [actual_hit_total,show layerCard (actualLabel R r) 1=1 from h1]
  have hc8 : Fintype.card (RootRed R r)=8 := by
    change Fintype.card {p : V // R r p}=8
    rw [Fintype.card_subtype]
    simpa only [sym r] using reg r
  have hpoint (p : RootRed R r) : 1+singleCount R r p≤highCount R r p := by
    have H := actual_skeleton_formula R r p sym tri reg hr
    have T := hmu p
    omega
  have hsum : (∑ p : RootRed R r, (1+singleCount R r p))=∑ p : RootRed R r, highCount R r p := by
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul,Nat.mul_one,hc8,hs1,ht9]
  have he (p : RootRed R r) : 1+singleCount R r p=highCount R r p := by
    have H1 := Finset.sum_erase_add (s := (Finset.univ : Finset (RootRed R r)))
      (f := fun z => 1+singleCount R r z) (Finset.mem_univ p)
    have H2 := Finset.sum_erase_add (s := (Finset.univ : Finset (RootRed R r)))
      (f := highCount R r) (Finset.mem_univ p)
    have H3 := Finset.sum_le_sum (s := (Finset.univ : Finset (RootRed R r)).erase p)
      (fun z _ => hpoint z)
    change (∑ z ∈ Finset.univ.erase p, (1+singleCount R r z))+(1+singleCount R r p)=(∑ z : RootRed R r, (1+singleCount R r z)) at H1
    change (∑ z ∈ Finset.univ.erase p, (1+singleCount R r z))≤(∑ z ∈ Finset.univ.erase p, highCount R r z) at H3
    rw [hsum] at H1
    have H4 := hpoint p
    omega
  obtain ⟨p,hp⟩ : ∃ p : RootRed R r, singleCount R r p≠0 := by
    by_contra! H
    simp [H] at hs1
  have hsmax : ∀ t : RootRed R r, singleCount R r t≤1 := by
    intro t
    have H := Finset.single_le_sum (f := singleCount R r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    rw [hs1] at H
    exact H
  have hsp : singleCount R r p=1 := by have H := hsmax p; omega
  have htp : highCount R r p=2 := by have H := he p; omega
  have hmp : actualSkeleton R r p=8 := by have H := actual_skeleton_formula R r p sym tri reg hr; omega
  have hother (t : RootRed R r) (hne : t≠p) : singleCount R r t=0 := by
    have H := Finset.sum_erase_add (s := (Finset.univ : Finset (RootRed R r)))
      (f := singleCount R r) (Finset.mem_univ p)
    rw [hs1,hsp] at H
    have ht := Finset.single_le_sum (f := singleCount R r) (fun _ _ => Nat.zero_le _)
      (show t∈(Finset.univ : Finset (RootRed R r)).erase p by simp [hne])
    omega
  let Q := (privateColumns R r p).filter (fun q => l q=3)
  have hQ : 1<Q.card := by change 1<highCount R r p; omega
  obtain ⟨q,hq,q',hq',hne⟩ := Finset.one_lt_card.mp hQ
  obtain ⟨t,ht,ht'⟩ := overlap p hmp q q' hne
    (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq').1
    (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hq').2
  have htR : R r t :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_erase.mp ht).2).1).2
  let z : RootRed R r := ⟨t,htR⟩
  have hz : z≠p := fun h => (Finset.mem_erase.mp ht).1 (congrArg Subtype.val h)
  have hz1 : highCount R r z=1 := by have H := he z; rw [hother z hz] at H; omega
  let Z := (privateColumns R r z).filter (fun q => l q=3)
  have hm : q∈Z := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp (Finset.mem_erase.mp ht).2).2⟩,(Finset.mem_filter.mp hq).2⟩
  have hm' : q'∈Z := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp (Finset.mem_erase.mp ht').2).2⟩,(Finset.mem_filter.mp hq').2⟩
  have hcard : Z.card≤1 := by change highCount R r z≤1; omega
  exact hne (Finset.card_le_one.mp hcard q hm q' hm')

#print axioms actual_hit_total
#print axioms actual_b1_ne_one_from_two_column_overlap
end R39Skeleton

namespace R39Skeleton

/-- Positions of the two 2-valent same-side vertices of a 4–6 vertex
path are exactly two apart; their midpoint is a true path neighbor. -/
theorem short_path_internal_same_side_overlap (n : ℕ) (hn : n≤6) (i j : Fin n)
    (hi : 0<i.val ∧ i.val+1<n)
    (hj : 0<j.val ∧ j.val+1<n) (hne : i≠j)
    (hpar : i.val%2=j.val%2) :
    ∃ k : Fin n, (k.val+1=i.val ∨ i.val+1=k.val) ∧
      (k.val+1=j.val ∨ j.val+1=k.val) := by
  have hnval : i.val≠j.val := fun h => hne (Fin.ext h)
  have hh : i.val+2=j.val ∨ j.val+2=i.val := by omega
  rcases hh with hh|hh
  · refine ⟨⟨i.val+1,by omega⟩,Or.inr rfl,Or.inl ?_⟩
    exact hh
  · refine ⟨⟨j.val+1,by omega⟩,Or.inl ?_,Or.inr rfl⟩
    exact hh

/-- Realization interface for the common overlap property of P4/P5/P6
plus disjoint matches and isolates, when the actual two columns
have already been identified with internal vertices on that path. -/
theorem short_path_realization_overlap {W : Type*} (n : ℕ) (hn : n≤6)
    (w : Fin n → W) (E : W → W → Prop)
    (edge : ∀ a b, (a.val+1=b.val ∨ b.val+1=a.val) → E (w a) (w b))
    (i j : Fin n) (hi : 0<i.val ∧ i.val+1<n) (hj : 0<j.val ∧ j.val+1<n)
    (hne : i≠j) (hpar : i.val%2=j.val%2) :
    ∃ t, E (w i) t ∧ E (w j) t := by
  obtain ⟨k,hi',hj'⟩ := short_path_internal_same_side_overlap n hn i j hi hj hne hpar
  exact ⟨w k,edge i k (hi'.elim Or.inr Or.inl),edge j k (hj'.elim Or.inr Or.inl)⟩

#print axioms short_path_internal_same_side_overlap
#print axioms short_path_realization_overlap
end R39Skeleton

namespace R39Skeleton

/-- The graph step in the b1=2 incident-edge argument: actual two
independent triple supports in the same no-isolate four-point layer
must be identical, not merely isomorphic. -/
theorem row_four_independent_triples_same {W : Type*} [DecidableEq W]
    (E : W → W → Prop) (U S T : Finset W) (hU : U.card=4)
    (hs : S⊆U) (ht : T⊆U) (hs3 : 3≤S.card) (ht3 : 3≤T.card)
    (hsI : ∀ a∈S, ∀ b∈S, ¬E a b) (htI : ∀ a∈T, ∀ b∈T, ¬E a b)
    (hneigh : ∀ a∈U, ∃ b∈U, E a b) : S=T := by
  have hsub : S∪T⊆U := Finset.union_subset hs ht
  have hcu := Finset.card_le_card hsub
  have hS := Finset.card_le_card (Finset.subset_union_left (s₁ := S) (s₂ := T))
  have hT := Finset.card_le_card (Finset.subset_union_right (s₁ := S) (s₂ := T))
  have hi := Finset.card_union_add_card_inter S T
  have hIp : 0<(S∩T).card := by omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hIp
  obtain ⟨y,hy,he⟩ := hneigh x (hs (Finset.mem_inter.mp hx).1)
  have hnot : y∉ S∪T := by
    intro hy'
    rcases Finset.mem_union.mp hy' with h|h
    · exact hsI x (Finset.mem_inter.mp hx).1 y h he
    · exact htI x (Finset.mem_inter.mp hx).2 y h he
  have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨hsub,fun h => hnot (h.symm ▸ hy)⟩)
  have eqS : S=S∪T := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
  have eqT : T=S∪T := Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
  exact eqS.trans eqT.symm

#print axioms row_four_independent_triples_same
end R39Skeleton

namespace R39Skeleton
open scoped BigOperators
open R39RootActual R39RootBudget R39CrossActual
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_b1_two_three_four (r : V)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (reg : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card=8)
    (h36 : Fintype.card V=36)
    (hr : ∀ q : RootBlack R r, actualLabel R r q=1 ∨
      actualLabel R r q=2 ∨ actualLabel R r q=3)
    (hmu : ∀ p : RootRed R r, 8≤actualSkeleton R r p)
    (overlap : ∀ p : RootRed R r, actualSkeleton R r p=8 →
      ∀ q q' : RootBlack R r, q≠q' →
      q∈privateColumns R r p → q'∈privateColumns R r p →
      actualLabel R r q=3 → actualLabel R r q'=3 →
      ∃ t, t∈(redTargets R r q).erase p.val ∧ t∈(redTargets R r q').erase p.val)
    (rows : ∀ x, layerEdges (inside R r) (actualLabel R r) 1 x+actualLabel R r x ≤
      layerEdges (inside R r) (actualLabel R r) 3 x+2) :
    layerCard (actualLabel R r) 1=2 ∨ layerCard (actualLabel R r) 1=3 ∨
      layerCard (actualLabel R r) 1=4 := by
  have hp := actual_b1_positive_from_mu_eight R r sym irr tri reg h36 hr hmu
  have hne := actual_b1_ne_one_from_two_column_overlap R r sym irr tri reg h36 hr hmu overlap
  have hle := actual_root_singletons_le_four (inside R r) (actualLabel R r)
    (fun a b => sym a.val b.val) hr (actual_root_black_card R r h36 (irr r) (reg r))
    (actual_root_label_total R r sym irr tri reg) (actual_degree_add_label R r sym reg) rows
  omega

/-- At b1=2, absent a permitted incident 8-edge skeleton, the two
high-hit supports are forced to coincide on the actual four-layer.
This isolates the final obstruction (two distinct red target
vertices sharing r and three actual high vertices). -/
theorem actual_two_targets_same_at_layer_four (r : V)
    (sym : ∀ a b, R a b ↔ R b a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (reg : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card=8)
    (hr : ∀ q : RootBlack R r, actualLabel R r q=1 ∨
      actualLabel R r q=2 ∨ actualLabel R r q=3)
    (p t : RootRed R r)
    (hsp : singleCount R r p=1) (hst : singleCount R r t=1)
    (hmp : 9≤actualSkeleton R r p) (hmt : 9≤actualSkeleton R r t)
    (hfour : layerCard (actualLabel R r) 3=4)
    (rows : ∀ x, layerEdges (inside R r) (actualLabel R r) 1 x+actualLabel R r x ≤
      layerEdges (inside R r) (actualLabel R r) 3 x+2) :
    (privateColumns R r p).filter (fun q => actualLabel R r q=3) =
      (privateColumns R r t).filter (fun q => actualLabel R r q=3) := by
  let U := Finset.univ.filter (fun q : RootBlack R r => actualLabel R r q=3)
  let S := (privateColumns R r p).filter (fun q => actualLabel R r q=3)
  let T := (privateColumns R r t).filter (fun q => actualLabel R r q=3)
  have h1 := actual_skeleton_formula R r p sym tri reg hr
  have h2 := actual_skeleton_formula R r t sym tri reg hr
  have hs3 : 3≤S.card := by change 3≤highCount R r p; omega
  have ht3 : 3≤T.card := by change 3≤highCount R r t; omega
  apply row_four_independent_triples_same (inside R r) U S T hfour
  · intro q hq; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hq).2⟩
  · intro q hq; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hq).2⟩
  · exact hs3
  · exact ht3
  · intro a ha b hb H
    have hpa : R p.val a.val := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    have hpb : R p.val b.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
    exact tri p.val a.val b.val hpa H ((sym p.val b.val).mp hpb)
  · intro a ha b hb H
    have hta : R t.val a.val := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    have htb : R t.val b.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
    exact tri t.val a.val b.val hta H ((sym t.val b.val).mp htb)
  · intro a ha
    have ha3 : actualLabel R r a=3 := (Finset.mem_filter.mp ha).2
    have hh := rows a
    have hhpos : 0<layerEdges (inside R r) (actualLabel R r) 3 a := by omega
    obtain ⟨b,hb⟩ := Finset.card_pos.mp hhpos
    have H := (Finset.mem_filter.mp hb).2
    exact ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,H.2⟩,(sym b.val a.val).mp H.1⟩

#print axioms actual_b1_two_three_four
#print axioms actual_two_targets_same_at_layer_four
end R39Skeleton

namespace R39Skeleton
open scoped BigOperators
open R39RootActual R39RootBudget R39CrossActual
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem same_high_support_violates_cap (r : V) (p t : RootRed R r) (hne : p≠t)
    (sym : ∀ a b, R a b ↔ R b a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (allhr : ∀ a (z : RootBlack R a), actualLabel R a z≤3)
    (H : (privateColumns R r p).filter (fun q => actualLabel R r q=3) =
      (privateColumns R r t).filter (fun q => actualLabel R r q=3))
    (h3 : 3≤highCount R r p) : False := by
  let Z := (privateColumns R r p).filter (fun q => actualLabel R r q=3)
  let e : RootBlack R r ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have hpt : ¬R t.val p.val := by
    intro h
    exact tri r t.val p.val t.property h ((sym r p.val).mp p.property)
  let t' : RootBlack R p.val := ⟨t.val,fun he => hne (Subtype.ext he.symm),hpt⟩
  have hnot : r∉Z.map e := by
    rintro hm
    obtain ⟨z,_,hz⟩ := Finset.mem_map.mp hm
    exact z.property.1 hz
  have hS : insert r (Z.map e) ⊆ redTargets R p.val t' := by
    intro a ha
    rcases Finset.mem_insert.mp ha with h|h
    · subst a
      simp [redTargets,rootRed,t',p.property,t.property,(sym r p.val).mp p.property]
    · obtain ⟨z,hz,hza⟩ := Finset.mem_map.mp h
      change z.val=a at hza
      subst a
      have hz' : z∈(privateColumns R r t).filter (fun q => actualLabel R r q=3) := H ▸ hz
      have hpz : R p.val z.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
      have htz : R t.val z.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hz').1).2
      simp [redTargets,rootRed,t',hpz,(sym t.val z.val).mp htz]
  have hh := Finset.card_le_card hS
  rw [Finset.card_insert_of_notMem hnot,Finset.card_map] at hh
  change highCount R r p+1≤actualLabel R p.val t' at hh
  have hh' := allhr p.val t'
  omega

theorem actual_incident_eight_at_two_single_targets (r : V) (p t : RootRed R r) (hne : p≠t)
    (sym : ∀ a b, R a b ↔ R b a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (reg : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card=8)
    (hr : ∀ q : RootBlack R r, actualLabel R r q=1 ∨
      actualLabel R r q=2 ∨ actualLabel R r q=3)
    (allhr : ∀ a (z : RootBlack R a), actualLabel R a z≤3)
    (hmu : ∀ u : RootRed R r, 8≤actualSkeleton R r u)
    (hsp : singleCount R r p=1) (hst : singleCount R r t=1)
    (hfour : layerCard (actualLabel R r) 3=4)
    (rows : ∀ x, layerEdges (inside R r) (actualLabel R r) 1 x+actualLabel R r x ≤
      layerEdges (inside R r) (actualLabel R r) 3 x+2) :
    actualSkeleton R r p=8 ∨ actualSkeleton R r t=8 := by
  by_contra! H
  have ⟨hp,ht⟩ := H
  have hmp : 9≤actualSkeleton R r p := by have HH := hmu p; omega
  have hmt : 9≤actualSkeleton R r t := by have HH := hmu t; omega
  have HH := actual_two_targets_same_at_layer_four R r sym tri reg hr p t hsp hst hmp hmt hfour rows
  apply same_high_support_violates_cap R r p t hne sym tri allhr HH
  have h := actual_skeleton_formula R r p sym tri reg hr
  omega

#print axioms same_high_support_violates_cap
#print axioms actual_incident_eight_at_two_single_targets
end R39Skeleton

namespace R39Skeleton
open scoped BigOperators
open R39RootActual R39RootBudget R39CrossActual
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_single_target (r : V)
    (sym : ∀ a b, R a b ↔ R b a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (reg : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card=8)
    (h9 : HasRedPair R 9)
    (q : RootBlack R r) (hq : actualLabel R r q=1) :
    ∃ p : RootRed R r, q∈privateColumns R r p ∧ singleCount R r p=1 := by
  have hpos : 0<(redTargets R r q).card := by
    change 0<actualLabel R r q
    omega
  obtain ⟨t,ht⟩ := Finset.card_pos.mp hpos
  have htr : R r t := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
  let p : RootRed R r := ⟨t,htr⟩
  have hqQ : q∈privateColumns R r p :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ht).2⟩
  refine ⟨p,hqQ,?_⟩
  let Z := (privateColumns R r p).filter (fun y => actualLabel R r y=1)
  have hm : q∈Z := Finset.mem_filter.mpr ⟨hqQ,hq⟩
  have hmax : Z.card≤1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact neighboring_single_tags_unique R r p sym tri reg h9
      (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have hmin : 0<Z.card := Finset.card_pos.mpr ⟨q,hm⟩
  change Z.card=1
  omega

/-- The two-singleton case of the same-root choice. The proven root
degree/count identity may provide hfour; no shape conclusion is assumed. -/
theorem actual_b1_two_selects_same_root (r : V)
    (sym : ∀ a b, R a b ↔ R b a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (reg : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card=8)
    (h9 : HasRedPair R 9)
    (hr : ∀ q : RootBlack R r, actualLabel R r q=1 ∨
      actualLabel R r q=2 ∨ actualLabel R r q=3)
    (allhr : ∀ a (z : RootBlack R a), actualLabel R a z≤3)
    (hmu : ∀ p : RootRed R r, 8≤actualSkeleton R r p)
    (htwo : layerCard (actualLabel R r) 1=2) (hfour : layerCard (actualLabel R r) 3=4)
    (rows : ∀ x, layerEdges (inside R r) (actualLabel R r) 1 x+actualLabel R r x ≤
      layerEdges (inside R r) (actualLabel R r) 3 x+2) :
    ∃ p : RootRed R r, actualSkeleton R r p=8 ∧
      ∃ q∈privateColumns R r p, actualLabel R r q=1 := by
  let S : Finset (RootBlack R r) := Finset.univ.filter (fun q => actualLabel R r q=1)
  have hp : 1<S.card := by change 1<layerCard (actualLabel R r) 1; omega
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hp
  have ha1 : actualLabel R r a=1 := (Finset.mem_filter.mp ha).2
  have hb1 : actualLabel R r b=1 := (Finset.mem_filter.mp hb).2
  obtain ⟨p,hap,hps⟩ := actual_single_target R r sym tri reg h9 a ha1
  obtain ⟨t,hbt,hts⟩ := actual_single_target R r sym tri reg h9 b hb1
  have hne : p≠t := by
    intro H; subst t
    exact hab (neighboring_single_tags_unique R r p sym tri reg h9 hap hbt ha1 hb1)
  rcases actual_incident_eight_at_two_single_targets R r p t hne sym tri reg hr allhr hmu
    hps hts hfour rows with H|H
  · exact ⟨p,H,a,hap,ha1⟩
  · exact ⟨t,H,b,hbt,hb1⟩

#print axioms actual_single_target
#print axioms actual_b1_two_selects_same_root
end R39Skeleton

namespace R39Skeleton
open scoped BigOperators
open R39RootActual R39RootBudget R39CrossActual
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_layer_three_eq_singles_add_two (r : V)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (reg : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card=8)
    (h36 : Fintype.card V=36)
    (hr : ∀ q : RootBlack R r, actualLabel R r q=1 ∨
      actualLabel R r q=2 ∨ actualLabel R r q=3) :
    layerCard (actualLabel R r) 3=layerCard (actualLabel R r) 1+2 := by
  let l := actualLabel R r
  have hc27 := actual_root_black_card R r h36 (irr r) (reg r)
  have h56 := actual_root_label_total R r sym irr tri reg
  have hp (q : RootBlack R r) : (1:ℕ)=
      (if l q=1 then 1 else 0)+(if l q=2 then 1 else 0)+(if l q=3 then 1 else 0) := by
    rcases hr q with h|h|h <;> simp [l,h]
  have hl (q : RootBlack R r) : l q=
      (if l q=1 then 1 else 0)+(if l q=2 then 2 else 0)+(if l q=3 then 3 else 0) := by
    rcases hr q with h|h|h <;> simp [l,h]
  have Hcard := Finset.sum_congr (rfl : (Finset.univ : Finset (RootBlack R r))=Finset.univ) (fun q _ => hp q)
  have Hlab := Finset.sum_congr (rfl : (Finset.univ : Finset (RootBlack R r))=Finset.univ) (fun q _ => hl q)
  simp_rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,
    Nat.mul_one,Finset.card_univ,hc27] at Hcard
  simp_rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,
    Nat.mul_one] at Hlab
  change 27=layerCard l 1+layerCard l 2+layerCard l 3 at Hcard
  change (∑ x,actualLabel R r x)=layerCard l 1+layerCard l 2*2+layerCard l 3*3 at Hlab
  rw [h56] at Hlab
  change layerCard l 3=layerCard l 1+2
  omega

#print axioms actual_layer_three_eq_singles_add_two
end R39Skeleton

namespace R39Skeleton
variable {W : Type} (E : W → W → Prop)

def W4Actual (a b : W) :=
  {p : W × W × W // E a p.1 ∧ E p.1 p.2.1 ∧ E p.2.1 p.2.2 ∧ E p.2.2 b}

noncomputable instance (a b : W) [Fintype W] [DecidableRel E] : Fintype (W4Actual E a b) := by
  unfold W4Actual
  infer_instance

def W3Tail (p b : W) :=
  {q : W × W // E p q.1 ∧ E q.1 q.2 ∧ E q.2 b}

/-- Reversal applies to actual walks, with repeats allowed, on the same
named endpoint pair. -/
def actual_w4_reverse (sym : ∀ x y, E x y ↔ E y x) (a b : W) :
    W4Actual E a b ≃ W4Actual E b a where
  toFun p := ⟨(p.val.2.2,p.val.2.1,p.val.1),
    (sym _ _).mp p.property.2.2.2,(sym _ _).mp p.property.2.2.1,
    (sym _ _).mp p.property.2.1,(sym _ _).mp p.property.1⟩
  invFun p := ⟨(p.val.2.2,p.val.2.1,p.val.1),
    (sym _ _).mp p.property.2.2.2,(sym _ _).mp p.property.2.2.1,
    (sym _ _).mp p.property.2.1,(sym _ _).mp p.property.1⟩
  left_inv := by rintro ⟨⟨p,q,t⟩,h⟩; rfl
  right_inv := by rintro ⟨⟨p,q,t⟩,h⟩; rfl

def actual_w4_split (a b : W) :
    W4Actual E a b ≃ (Σ p : {p : W // E a p}, W3Tail E p.val b) where
  toFun p := ⟨⟨p.val.1,p.property.1⟩,⟨p.val.2,p.property.2⟩⟩
  invFun p := ⟨(p.1.val,p.2.val),p.1.property,p.2.property⟩
  left_inv := by rintro ⟨⟨p,q,t⟩,h⟩; rfl
  right_inv := by rintro ⟨⟨p,hp⟩,⟨⟨q,t⟩,hqt⟩⟩; rfl

theorem p6_terminal_actual_w4_switch [Fintype W] [DecidableRel E]
    (sym : ∀ x y, E x y ↔ E y x) (u z : W) (m excess : ℕ)
    (hlo : 8≤m)
    (h_forward : Fintype.card (W4Actual E u z)=99+m+excess)
    (h_reverse : Fintype.card (W4Actual E z u)=107) :
    m=8 ∧ excess=0 := by
  have H := Fintype.card_congr (actual_w4_reverse E sym u z)
  omega

#print axioms actual_w4_reverse
#print axioms actual_w4_split
#print axioms p6_terminal_actual_w4_switch
end R39Skeleton
