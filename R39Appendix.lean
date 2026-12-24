module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.NormNum
public import R39Skeleton
@[expose] public section


namespace R39Appendix
open scoped BigOperators
variable {W A : Type*} [Fintype W] [LinearOrder W] [Fintype A] [DecidableEq A]

def coverLoad (C : W → Finset A) (a : A) : ℕ :=
  (Finset.univ.filter (fun w => a∈C w)).card

def pairLoad (C : W → Finset A) (a : A) : ℕ :=
  ∑ w : W, ∑ z : W, if w<z ∧ a∈C w ∧ a∈C z then 1 else 0

theorem point_cover_bound (C : W → Finset A) (a : A) (h : coverLoad C a≤2) :
    coverLoad C a≤1+pairLoad C a := by
  by_cases H : coverLoad C a≤1
  · omega
  · obtain ⟨w,hw,z,hz,hne⟩ := Finset.one_lt_card.mp (show 1<coverLoad C a by omega)
    have hw' := (Finset.mem_filter.mp hw).2
    have hz' := (Finset.mem_filter.mp hz).2
    have step (w z : W) (hl : w<z) (hw : a∈C w) (hz : a∈C z) : 1≤pairLoad C a := by
      have h1 := Finset.single_le_sum
        (s := (Finset.univ : Finset W))
        (f := fun y => if w<y ∧ a∈C w ∧ a∈C y then (1:ℕ) else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)
      have h2 := Finset.single_le_sum
        (s := (Finset.univ : Finset W))
        (f := fun x => ∑ y : W, if x<y ∧ a∈C x ∧ a∈C y then (1:ℕ) else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
      have hh : (if w<z ∧ a∈C w ∧ a∈C z then (1:ℕ) else 0)=1 := by simp [hl,hw,hz]
      change (if w<z ∧ a∈C w ∧ a∈C z then (1:ℕ) else 0) ≤ ∑ y : W, if w<y ∧ a∈C w ∧ a∈C y then 1 else 0 at h1
      rw [hh] at h1
      exact h1.trans h2
    have H1 : 1≤pairLoad C a := by
      rcases lt_or_gt_of_ne hne with hlt|hgt
      · exact step w z hlt hw' hz'
      · exact step z w hgt hz' hw'
    omega

theorem coverLoad_double_count (C : W → Finset A) :
    (∑ a : A, coverLoad C a)=∑ w : W, (C w).card := by
  have H (a : A) : coverLoad C a=∑ w : W, if a∈C w then (1:ℕ) else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
    rfl
  simp_rw [H]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [← Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
  simp

theorem pairLoad_double_count (C : W → Finset A) :
    (∑ a : A, pairLoad C a)=
      ∑ w : W, ∑ z : W, if w<z then ((C w)∩(C z)).card else 0 := by
  unfold pairLoad
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : w<z
  · simp only [h,true_and,if_true]
    rw [← Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
    congr 1
    ext a
    simp
  · simp [h]

/-- Zero triple overlap, after summing the true pair intersections rather
than treating the ordered incidences as a single edge. -/
theorem families_at_most_two (C : W → Finset A) (h : ∀ a, coverLoad C a≤2) :
    (∑ w : W, (C w).card) ≤
      Fintype.card A + ∑ w : W, ∑ z : W, if w<z then ((C w)∩(C z)).card else 0 := by
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset A))
    (fun a _ => point_cover_bound C a (h a))
  simpa only [coverLoad_double_count,pairLoad_double_count,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul,Nat.mul_one] using H

/-- Exact scalar core of the seven-matching elimination (Appendix A).
The parameters n_j are the counts of actual W vertices with j hits. -/
theorem seven_matching_volume_impossible (n3 n4 n5 n6 E33 E34 : ℕ)
    (hcard : n3+n4+n5+n6=20) (hhit : 3*n3+4*n4+5*n5+6*n6=84)
    (hpair : 2*E33+E34≤5*n3)
    (hcover : 16*n3+8*n4+4*n5+2*n6≤128+2*E33+E34) : False := by omega

#print axioms families_at_most_two
#print axioms seven_matching_volume_impossible
end R39Appendix

namespace R39Appendix
open scoped BigOperators
variable {V W A : Type*} [Fintype W] [LinearOrder W] [DecidableEq V]
  [Fintype A] [DecidableEq A]

/-- Actual size-nine-set formulation from the parent graph embedding premise. -/
theorem no_nine_finset (R : V → V → Prop)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (U : Finset V) (hu : U.card=9) :
    ¬ (∀ a∈U, ∀ b∈U, ¬R a b) := by
  intro h
  have H : Fintype.card (Fin 9) ≤ Fintype.card {v : V // v∈U} := by
    rw [Fintype.card_fin,Fintype.card_coe,hu]
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le H
  obtain ⟨i,j,_,hr⟩ := h9 (f.trans ⟨Subtype.val,Subtype.val_injective⟩)
  exact h (f i).val (f i).property (f j).val (f j).property hr

/-- A common matching choice for two distinct outside vertices forces the
actual red edge between those vertices; the outside points are not
assumed adjacent just because two chosen families meet. -/
theorem shared_choice_red (R : V → V → Prop) (outside : W ↪ V)
    (pick : A → Finset V) (C : W → Finset A)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (h7 : ∀ a, (pick a).card=7)
    (ind : ∀ a x, x∈pick a → ∀ y∈pick a, ¬R x y)
    (notin : ∀ (w : W) a, outside w∉pick a)
    (hit : ∀ w a, a∈C w → ∀ x∈pick a, ¬R (outside w) x)
    (w z : W) (hne : w≠z) {a : A} (hw : a∈C w) (hz : a∈C z) :
    R (outside w) (outside z) := by
  by_contra H
  have hne' : outside w≠outside z := fun h => hne (outside.injective h)
  let U := insert (outside w) (insert (outside z) (pick a))
  have hu : U.card=9 := by
    dsimp [U]
    rw [Finset.card_insert_of_notMem (by simp [hne',notin w a]),
      Finset.card_insert_of_notMem (notin z a),h7 a]
  apply no_nine_finset R h9 U hu
  intro x hx y hy
  simp only [U,Finset.mem_insert] at hx hy
  rcases hx with hx|hx|hx <;> rcases hy with hy|hy|hy
  all_goals try subst x
  all_goals try subst y
  · exact irr _
  · exact H
  · exact hit w a hw _ hy
  · exact fun h => H ((sym _ _).mp h)
  · exact irr _
  · exact hit z a hz _ hy
  · exact fun h => hit w a hw _ hx ((sym _ _).mp h)
  · exact fun h => hit z a hz _ hx ((sym _ _).mp h)
  · exact ind a _ hx _ hy

theorem actual_families_have_no_triple (R : V → V → Prop) (outside : W ↪ V)
    (C : W → Finset A) (noTri : ∀ a b c, R a b → R b c → ¬R c a)
    (force : ∀ (w z : W), w≠z → ∀ a, a∈C w → a∈C z → R (outside w) (outside z)) :
    ∀ a, coverLoad C a≤2 := by
  intro a
  by_contra! H
  let X := Finset.univ.filter (fun w => a∈C w)
  change 2<X.card at H
  obtain ⟨w,hw,z,hz,hn⟩ := Finset.one_lt_card.mp (show 1<X.card by omega)
  have hei : ∃ y∈X, y≠w ∧ y≠z := by
    by_contra! HH
    have hsub : X ⊆ ({w,z}:Finset W) := by
      intro y hy
      have HH' := HH y hy
      simp only [Finset.mem_insert,Finset.mem_singleton]
      by_cases hyw : y=w
      · exact Or.inl hyw
      · exact Or.inr (HH' hyw)
    have hc := Finset.card_le_card hsub
    simp [hn] at hc
    omega
  obtain ⟨y,hy,hyw,hyz⟩ := hei
  exact noTri (outside w) (outside z) (outside y)
    (force w z hn a (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp hz).2)
    (force z y hyz.symm a (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp hy).2)
    (force y w hyw a (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hw).2)

#print axioms shared_choice_red
#print axioms actual_families_have_no_triple
end R39Appendix

namespace R39Appendix

def Selector {I : Type*} (s : I → Option Bool) (f : I → Bool) : Prop :=
  ∀ i b, s i=some b → f i=b

/-- The 7-bit matching families are free in precisely the untouched
coordinates. This triangular equivalence also works for arbitrary I. -/
def selectorFreeEquiv {I : Type*} (s : I → Option Bool) :
    {f : I → Bool // Selector s f} ≃ ({i : I // s i=none} → Bool) where
  toFun f i := f.val i.val
  invFun g :=
    ⟨fun i => if h : s i=none then g ⟨i,h⟩ else (s i).getD false, by
      intro i b hb
      simp [hb]⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    cases hs : s i with
    | none => simp [hs]
    | some b =>
      have H := f.property i b hs
      simp [hs,H]
  right_inv g := by
    funext i
    simp [i.property]

instance {I : Type*} [Fintype I] (s : I → Option Bool) : DecidablePred (Selector s) := fun f => by
  unfold Selector
  infer_instance

theorem selector_family_card {I : Type*} [Fintype I] [DecidableEq I]
    (s : I → Option Bool) :
    let C := (Finset.univ : Finset (I → Bool)).filter (Selector s)
    C.card=2 ^ ((Finset.univ : Finset I).filter (fun i => s i=none)).card := by
  classical
  dsimp only
  have hc := Fintype.card_congr (selectorFreeEquiv s)
  simpa [Fintype.card_subtype,Fintype.card_fun] using hc

#print axioms selectorFreeEquiv
#print axioms selector_family_card
end R39Appendix

namespace R39Appendix

def mergeSelector {I : Type*} (s t : I → Option Bool) (i : I) : Option Bool :=
  match s i with
  | none => t i
  | some b => some b

theorem merge_selector_iff {I : Type*} (s t : I → Option Bool) (f : I → Bool)
    (h : ∀ i, s i=none ∨ t i=none) :
    Selector (mergeSelector s t) f ↔ Selector s f ∧ Selector t f := by
  constructor
  · intro H
    constructor
    · intro i b hi
      apply H i b
      simp [mergeSelector,hi]
    · intro i b hi
      apply H i b
      have hs : s i=none := (h i).resolve_right (by simp [hi])
      simp [mergeSelector,hs,hi]
  · rintro ⟨hs,ht⟩ i b hmerge
    cases hi : s i with
    | none => exact ht i b (by simpa [mergeSelector,hi] using hmerge)
    | some c =>
      apply hs i b
      simpa [mergeSelector,hi] using hmerge

theorem selector_intersection_card {I : Type*} [Fintype I] [DecidableEq I]
    (s t : I → Option Bool) (hd : ∀ i, s i=none ∨ t i=none) :
    let Cs := (Finset.univ : Finset (I → Bool)).filter (Selector s)
    let Ct := (Finset.univ : Finset (I → Bool)).filter (Selector t)
    let S := (Finset.univ : Finset I).filter (fun i => s i≠none)
    let T := (Finset.univ : Finset I).filter (fun i => t i≠none)
    (Cs∩Ct).card=2^(Fintype.card I-S.card-T.card) := by
  classical
  dsimp only
  let S := (Finset.univ : Finset I).filter (fun i => s i≠none)
  let T := (Finset.univ : Finset I).filter (fun i => t i≠none)
  have he : ((Finset.univ : Finset (I → Bool)).filter (Selector s)) ∩
      ((Finset.univ : Finset (I → Bool)).filter (Selector t))=
      (Finset.univ : Finset (I → Bool)).filter (Selector (mergeSelector s t)) := by
    ext f
    simp [merge_selector_iff s t f hd]
  have hdis : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact (hd x).elim (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hx').2
  have hUnion : (Finset.univ : Finset I).filter (fun i => mergeSelector s t i≠none)=S∪T := by
    ext x
    rw [Finset.mem_filter, Finset.mem_union]
    change (_ ∧ _) ↔ (x ∈ S ∨ x ∈ T)
    dsimp [S,T]
    rw [Finset.mem_filter, Finset.mem_filter]
    cases hx : s x <;> simp [mergeSelector,hx]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset I)) (fun i => mergeSelector s t i≠none)
  rw [hUnion,Finset.card_union_of_disjoint hdis,Finset.card_univ] at hsum
  have hc : ((Finset.univ : Finset I).filter (fun i => mergeSelector s t i=none)).card=
      Fintype.card I-S.card-T.card := by
    have hh : ((Finset.univ : Finset I).filter (fun i => ¬mergeSelector s t i≠none))=
        ((Finset.univ : Finset I).filter (fun i => mergeSelector s t i=none)) := by
      ext i
      simp
    rw [hh] at hsum
    omega
  rw [he,selector_family_card,hc]

#print axioms selector_intersection_card
end R39Appendix

namespace R39Appendix
inductive Shape5 where
  | p3k2 | p5 | fork
  deriving DecidableEq

def shapeEdges : Shape5 → List (Fin 5 × Fin 5)
  | .p3k2 => [(0,1),(1,2),(3,4)]
  | .p5 => [(0,1),(1,2),(2,3),(3,4)]
  | .fork => [(0,1),(0,2),(0,3),(3,4)]

def shapeRel (s : Shape5) (i j : Fin 5) : Prop :=
  (i,j) ∈ shapeEdges s ∨ (j,i) ∈ shapeEdges s

instance (s : Shape5) : DecidableRel (shapeRel s) := fun _ _ => by
  unfold shapeRel
  infer_instance

def shapeBlack (s : Shape5) (n : ℕ) : Finset (Finset (Fin 5)) :=
  ((Finset.univ : Finset (Fin 5)).powersetCard n).filter
    (fun F => ∀ i ∈ F, ∀ j ∈ F, ¬ shapeRel s i j)

theorem nonstar_three_count (s : Shape5) : (shapeBlack s 3).card≤2 := by
  cases s <;> decide

theorem nonstar_no_four (s : Shape5) : (shapeBlack s 4).card=0 := by
  cases s <;> decide

/-- With three high-frequency targets, three distinct independent three-sets
cannot all be realized inside any one of the nonstar five-vertex shapes. -/
theorem nonstar_pigeonhole (s : Shape5) (L : Fin 3 → Finset (Fin 5))
    (hm : ∀ i, L i∈shapeBlack s 3) : ∃ i j, i≠j ∧ L i=L j := by
  by_contra! H
  have he : Function.Injective L := fun a b h => by
    by_contra hn
    exact H a b hn h
  let e : Fin 3 ↪ {F // F∈shapeBlack s 3} :=
    ⟨fun i => ⟨L i,hm i⟩,fun _ _ h => he (congrArg (fun x : {F // F∈shapeBlack s 3} => x.val) h)⟩
  have hc := Fintype.card_le_of_embedding e
  rw [Fintype.card_fin,Fintype.card_coe] at hc
  have H' := nonstar_three_count s
  omega

#print axioms nonstar_three_count
#print axioms nonstar_no_four
#print axioms nonstar_pigeonhole
end R39Appendix

namespace R39Appendix
open scoped BigOperators
variable {W : Type*} [DecidableEq W]

/-- Transfers the finite three-set bound to a real named five-vertex
layer, preserving actual vertices and red edges. -/
theorem actual_nonstar_pigeonhole (s : Shape5) (e : Fin 5 ↪ W) (R : W → W → Prop)
    (hred : ∀ i j, shapeRel s i j → R (e i) (e j))
    (L : Fin 3 → Finset W) (hcover : ∀ j x, x∈L j → ∃ i, e i=x)
    (hcard : ∀ j, (L j).card=3)
    (hind : ∀ j x, x∈L j → ∀ y∈L j, ¬R x y) :
    ∃ i j, i≠j ∧ L i=L j := by
  let U (j : Fin 3) : Finset (Fin 5) := Finset.univ.filter (fun i => e i∈L j)
  have hmap (j : Fin 3) : (U j).map e=L j := by
    ext x
    simp only [Finset.mem_map,U,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact hi
    · intro hx
      obtain ⟨i,hi⟩ := hcover j x hx
      exact ⟨i,hi.symm ▸ hx,hi⟩
  have hm (j : Fin 3) : U j∈shapeBlack s 3 := by
    have hc : (U j).card=3 := by rw [←Finset.card_map e,hmap j,hcard j]
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hc⟩,?_⟩
    intro i hi k hk H
    exact hind j (e i) (Finset.mem_filter.mp hi).2 (e k) (Finset.mem_filter.mp hk).2 (hred i k H)
  obtain ⟨i,j,hne,h⟩ := nonstar_pigeonhole s U hm
  exact ⟨i,j,hne,(hmap i).symm.trans ((congrArg (fun f => Finset.map e f) h).trans (hmap j))⟩

#print axioms actual_nonstar_pigeonhole
end R39Appendix

namespace R39Appendix
open scoped BigOperators
variable {W A : Type*} [Fintype W] [LinearOrder W] [Fintype A] [DecidableEq A]

/-- Once the actual family is bound, all finite sums of the seven matching
contradiction are proved together. pairBudget is the separate geometric
t=3 outside-red-degree <=5 obligation. -/
theorem seven_matching_actual_families_impossible
    (C : W → Finset A) (t : W → ℕ) (hW : Fintype.card W=20)
    (hA : Fintype.card A=128) (ht : ∀ w, 3≤t w ∧ t w≤6)
    (hTot : (∑ w : W, t w)=84)
    (hCard : ∀ w, (C w).card=2^(7-t w))
    (hNoThree : ∀ a, coverLoad C a≤2)
    (pairBudget : (∑ w : W, ∑ z : W, if w<z then ((C w)∩(C z)).card else 0) ≤
      5 * (Finset.univ.filter (fun w => t w=3)).card) : False := by
  let n (j : ℕ) := (Finset.univ.filter (fun w => t w=j)).card
  have hx (w : W) : t w=3 ∨ t w=4 ∨ t w=5 ∨ t w=6 := by have ⟨H,J⟩ := ht w; omega
  have h1 (w : W) : (1:ℕ) = (if t w=3 then 1 else 0)+(if t w=4 then 1 else 0)+
      (if t w=5 then 1 else 0)+(if t w=6 then 1 else 0) := by
    rcases hx w with H|H|H|H <;> simp [H]
  have h2 (w : W) : t w = (if t w=3 then 3 else 0)+(if t w=4 then 4 else 0)+
      (if t w=5 then 5 else 0)+(if t w=6 then 6 else 0) := by
    rcases hx w with H|H|H|H <;> simp [H]
  have h3 (w : W) : (C w).card = (if t w=3 then 16 else 0)+(if t w=4 then 8 else 0)+
      (if t w=5 then 4 else 0)+(if t w=6 then 2 else 0) := by
    rw [hCard w]
    rcases hx w with H|H|H|H <;> norm_num [H]
  have H1 := Finset.sum_congr (rfl : (Finset.univ : Finset W) = Finset.univ) (fun w _ => h1 w)
  have H2 := Finset.sum_congr (rfl : (Finset.univ : Finset W) = Finset.univ) (fun w _ => h2 w)
  have H3 := Finset.sum_congr (rfl : (Finset.univ : Finset W) = Finset.univ) (fun w _ => h3 w)
  simp_rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.card_univ,
    Nat.nsmul_eq_mul,Nat.mul_one,hW] at H1
  simp_rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul] at H2 H3
  rw [hTot] at H2
  change 20=n 3+n 4+n 5+n 6 at H1
  change 84=n 3*3+n 4*4+n 5*5+n 6*6 at H2
  change (∑ w, (C w).card)=n 3*16+n 4*8+n 5*4+n 6*2 at H3
  have hh := families_at_most_two C hNoThree
  rw [hA,H3] at hh
  change _≤5*n 3 at pairBudget
  omega

#print axioms seven_matching_actual_families_impossible
end R39Appendix

namespace R39Appendix

/-- The P4 private-target pairing in the b1=3 star cannot give a
fixed-point-free involution on its three named targets. -/
theorem no_fixed_point_free_three_involution (f : Fin 3 → Fin 3)
    (hf : ∀ x, f (f x)=x) (hn : ∀ x, f x≠x) : False := by
  have h0 : f 0=1 ∨ f 0=2 := by
    have h := hn 0
    have ht := (f 0).isLt
    have hval : (f 0).val ≠ 0 := fun he => h (Fin.ext he)
    have hh : (f 0).val=1 ∨ (f 0).val=2 := by omega
    exact hh.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
  rcases h0 with h|h
  · have h1 : f 1=0 := by simpa [h] using hf 0
    have h2 := hn 2
    have hi : f 2=0 ∨ f 2=1 := by
      have ht := (f 2).isLt
      have hval : (f 2).val≠2 := fun he => h2 (Fin.ext he)
      have hh : (f 2).val=0 ∨ (f 2).val=1 := by omega
      exact hh.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
    rcases hi with hi|hi
    · have H := hf 2; rw [hi,h] at H; contradiction
    · have H := hf 2; rw [hi,h1] at H; contradiction
  · have h2 : f 2=0 := by simpa [h] using hf 0
    have h1 := hn 1
    have hi : f 1=0 ∨ f 1=2 := by
      have ht := (f 1).isLt
      have hval : (f 1).val≠1 := fun he => h1 (Fin.ext he)
      have hh : (f 1).val=0 ∨ (f 1).val=2 := by omega
      exact hh.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
    rcases hi with hi|hi
    · have H := hf 1; rw [hi,h] at H; contradiction
    · have H := hf 1; rw [hi,h2] at H; contradiction

#print axioms no_fixed_point_free_three_involution

section RootSwap
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (R : V → V → Prop) [DecidableRel R]

def commonBlack (u z : V) : Finset V :=
  Finset.univ.filter (fun w => (w≠u ∧ ¬R u w) ∧ (w≠z ∧ ¬R z w))

def sharedT (u z v : V) : Finset V := (commonBlack R u z).filter (R v)
def sharedU (u z v : V) : Finset V := (commonBlack R u z) \ (sharedT R u z v)
def rootSide (u v : V) : Finset V := Finset.univ.filter (fun w => R u w ∧ w≠v)
def uSingles (u z v : V) : Finset V :=
  (sharedU R u z v).filter (fun w => ((rootSide R u v).filter (R w)).card=1)

theorem actual_p6_q_switch (u z v : V) :
    uSingles R z u v =
      (sharedU R u z v).filter (fun w => ((rootSide R z v).filter (R w)).card=1) := by
  have H : commonBlack R z u=commonBlack R u z := by
    ext w
    simp [commonBlack,and_comm]
  simp [uSingles,sharedU,sharedT,H]

#print axioms actual_p6_q_switch
end RootSwap
end R39Appendix

namespace R39Appendix
open scoped BigOperators
variable {W A : Type*} [Fintype W] [LinearOrder W] [Fintype A] [DecidableEq A]

/-- Pair incidence budget from genuine red adjacency of intersecting
families and outside red degrees at the t=3 endpoints. -/
theorem actual_pair_budget (C : W → Finset A) (t : W → ℕ)
    (red : W → W → Prop) [DecidableRel red] (sym : ∀ x y, red x y ↔ red y x)
    (hdeg : ∀ w, t w=3 → (Finset.univ.filter (red w)).card≤5)
    (hp : ∀ w z, w≠z →
      ((C w)∩(C z)).card ≤
        if red w z then (if t w=3 then 1 else 0)+(if t z=3 then 1 else 0) else 0) :
    (∑ w : W, ∑ z : W, if w<z then ((C w)∩(C z)).card else 0) ≤
      5*(Finset.univ.filter (fun w => t w=3)).card := by
  let f := fun w z : W => if w<z then ((C w)∩(C z)).card else 0
  let g := fun w z : W => if red w z ∧ t w=3 then (1:ℕ) else 0
  have hpair (w z : W) : f w z+f z w≤g w z+g z w := by
    rcases lt_trichotomy w z with h|h|h
    · have H := hp w z h.ne
      by_cases Hred : red w z
      · simpa [f,g,h,not_lt_of_ge h.le,Hred,(sym w z).mp Hred] using H
      · have H' : ¬red z w := fun h => Hred ((sym w z).mpr h)
        simpa [f,g,h,not_lt_of_ge h.le,Hred,H'] using H
    · subst z
      simp [f]
    · have H := hp z w h.ne
      by_cases Hred : red z w
      · simpa [f,g,h,not_lt_of_ge h.le,Hred,(sym z w).mp Hred,add_comm] using H
      · have H' : ¬red w z := fun h => Hred ((sym z w).mpr h)
        simpa [f,g,h,not_lt_of_ge h.le,Hred,H'] using H
  have Htot := Finset.sum_le_sum (s := (Finset.univ : Finset W))
    (fun w _ => Finset.sum_le_sum (s := (Finset.univ : Finset W)) (fun z _ => hpair w z))
  simp only [Finset.sum_add_distrib] at Htot
  rw [Finset.sum_comm (f := fun w z : W => f z w),Finset.sum_comm (f := fun w z : W => g z w)] at Htot
  have hg (w : W) : (∑ z : W, g w z)≤if t w=3 then 5 else 0 := by
    by_cases h : t w=3
    · simp only [g,h,and_true,if_true]
      rw [← Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
      exact hdeg w h
    · simp [g,h]
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset W)) (fun w _ => hg w)
  rw [← Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul] at H
  change (∑ w : W, ∑ z : W, f w z)≤_
  omega

#print axioms actual_pair_budget
end R39Appendix

namespace R39Appendix
open scoped BigOperators
variable {W : Type*} [Fintype W] [LinearOrder W]

/-- Exact seven-pair finite family contradiction. The two remaining
geometric data obligations are made explicit: total/minimum hits,
and a common choice yields a red pair with disjoint hit coordinates. -/
theorem actual_seven_bit_matching_impossible
    (s : W → Fin 7 → Option Bool) (red : W → W → Prop) [DecidableRel red]
    (sym : ∀ w z, red w z ↔ red z w)
    (hW : Fintype.card W=20)
    (t : W → ℕ)
    (htEq : ∀ w, t w=((Finset.univ : Finset (Fin 7)).filter (fun i => s w i≠none)).card)
    (ht : ∀ w, 3≤t w ∧ t w≤6) (hsum : (∑ w : W,t w)=84)
    (hdeg : ∀ w,t w=3 → (Finset.univ.filter (red w)).card≤5)
    (htri : ∀ a b c, red a b → red b c → ¬ red c a)
    (hshared : ∀ w z, w≠z → ∀ f, Selector (s w) f → Selector (s z) f →
      red w z ∧ ∀ i, s w i=none ∨ s z i=none) : False := by
  let C (w : W) : Finset (Fin 7 → Bool) :=
    Finset.univ.filter (Selector (s w))
  have hCard (w : W) : (C w).card=2^(7-t w) := by
    have hc := selector_family_card (s w)
    have HH := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 7))) (fun i => s w i=none)
    rw [Finset.card_univ,Fintype.card_fin] at HH
    change (C w).card=2^(7-t w)
    rw [hc]
    have H : ((Finset.univ : Finset (Fin 7)).filter (fun i => s w i=none)).card=7-t w := by
      have he := htEq w
      change ((Finset.univ : Finset (Fin 7)).filter (fun i => s w i=none)).card+
        ((Finset.univ : Finset (Fin 7)).filter (fun i => s w i≠none)).card=7 at HH
      omega
    rw [H]
  have hp (w z : W) (hn : w≠z) :
      ((C w)∩(C z)).card ≤
        if red w z then (if t w=3 then 1 else 0)+(if t z=3 then 1 else 0) else 0 := by
    by_cases hN : ((C w)∩(C z)).Nonempty
    · obtain ⟨f,hf⟩ := hN
      have hww := (Finset.mem_filter.mp (Finset.mem_inter.mp hf).1).2
      have hzz := (Finset.mem_filter.mp (Finset.mem_inter.mp hf).2).2
      obtain ⟨hred,hd⟩ := hshared w z hn f hww hzz
      have hc := selector_intersection_card (s w) (s z) hd
      change ((C w)∩(C z)).card=2^(Fintype.card (Fin 7) -
        ((Finset.univ : Finset (Fin 7)).filter (fun i => s w i≠none)).card -
        ((Finset.univ : Finset (Fin 7)).filter (fun i => s z i≠none)).card) at hc
      rw [Fintype.card_fin,←htEq w,←htEq z] at hc
      let S := (Finset.univ : Finset (Fin 7)).filter (fun i => s w i≠none)
      let T := (Finset.univ : Finset (Fin 7)).filter (fun i => s z i≠none)
      have hdis : Disjoint S T := by
        apply Finset.disjoint_left.mpr
        intro i hi hi'
        exact (hd i).elim (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hi').2
      have hcap := Finset.card_le_univ (S∪T)
      rw [Finset.card_union_of_disjoint hdis,Fintype.card_fin] at hcap
      change ((Finset.univ : Finset (Fin 7)).filter (fun i => s w i≠none)).card+
        ((Finset.univ : Finset (Fin 7)).filter (fun i => s z i≠none)).card ≤ 7 at hcap
      rw [←htEq w,←htEq z] at hcap
      have hw := ht w
      have hz := ht z
      have H : (t w=3 ∧ t z=3) ∨ (t w=3 ∧ t z=4) ∨ (t w=4 ∧ t z=3) := by omega
      rw [hc,if_pos hred]
      rcases H with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> norm_num [a,b]
    · have H : ((C w)∩(C z))=∅ := Finset.not_nonempty_iff_eq_empty.mp hN
      simp [H]
  have hNo (f : Fin 7 → Bool) : coverLoad C f≤2 := by
    let F := Finset.univ.filter (fun w => f∈C w)
    change F.card≤2
    by_contra! H
    obtain ⟨w,hw,z,hz,hn⟩ := Finset.one_lt_card.mp (show 1<F.card by omega)
    have hei : ∃ y∈F, y≠w ∧ y≠z := by
      by_contra! HH
      have hsub : F⊆({w,z}:Finset W) := by
        intro y hy
        simp only [Finset.mem_insert,Finset.mem_singleton]
        by_cases hyw : y=w
        · exact Or.inl hyw
        · exact Or.inr (HH y hy hyw)
      have hc := Finset.card_le_card hsub
      simp [hn] at hc
      omega
    obtain ⟨y,hy,hyw,hyz⟩ := hei
    have Hs (u : W) (hu : u∈F) : Selector (s u) f :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hu).2).2
    exact htri w z y (hshared w z hn f (Hs w hw) (Hs z hz)).1
      (hshared z y hyz.symm f (Hs z hz) (Hs y hy)).1
      (hshared y w hyw f (Hs y hy) (Hs w hw)).1
  exact seven_matching_actual_families_impossible C t hW (by rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]; decide) ht hsum hCard hNo
    (actual_pair_budget C t red sym hdeg hp)

#print axioms actual_seven_bit_matching_impossible
end R39Appendix

namespace R39Appendix
open scoped BigOperators
variable {V W : Type*} [DecidableEq V] [Fintype W] [LinearOrder W]

/-- Realize the two-family intersection interface on actual matching
endpoints, not a separately assigned abstract red relation. s holds the
forced allowed choice, i.e. the mate of the actual marked red hit. -/
theorem actual_matching_choices_shared (R : V → V → Prop) (outside : W ↪ V)
    (endpt : Fin 7 × Bool ↪ V) (s : W → Fin 7 → Option Bool)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (hoff : ∀ i j b c, i≠j → ¬R (endpt (i,b)) (endpt (j,c)))
    (hOut : ∀ w i b, outside w≠endpt (i,b))
    (hmark : ∀ w i b, s w i=some b ↔ R (outside w) (endpt (i,!b)))
    (w z : W) (hn : w≠z) (f : Fin 7 → Bool)
    (hw : Selector (s w) f) (hz : Selector (s z) f) :
    R (outside w) (outside z) ∧ ∀ i, s w i=none ∨ s z i=none := by
  let pick (e : Fin 7 → Bool) : Finset V :=
    Finset.univ.map ⟨fun i => endpt (i,e i),fun _ _ h => congrArg Prod.fst (endpt.injective h)⟩
  let C (w : W) : Finset (Fin 7 → Bool) := Finset.univ.filter (Selector (s w))
  have h7 (e : Fin 7 → Bool) : (pick e).card=7 := by simp [pick]
  have hp (e : Fin 7 → Bool) (x : V) (hx : x∈pick e) : ∃ i, endpt (i,e i)=x := by
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hx
    exact ⟨i,hi⟩
  have hI (e : Fin 7 → Bool) (x : V) (hx : x∈pick e) (y : V) (hy : y∈pick e) : ¬R x y := by
    obtain ⟨i,rfl⟩ := hp e x hx
    obtain ⟨j,rfl⟩ := hp e y hy
    by_cases h : i=j
    · subst j
      exact irr _
    · exact hoff i j (e i) (e j) h
  have hnot (w : W) (e : Fin 7 → Bool) : outside w∉pick e := by
    intro H
    obtain ⟨i,hi⟩ := hp e _ H
    exact hOut w i (e i) hi.symm
  have hhit (w : W) (e : Fin 7 → Bool) (he : e∈C w)
      (x : V) (hx : x∈pick e) : ¬ R (outside w) x := by
    obtain ⟨i,rfl⟩ := hp e x hx
    intro h
    have hx' : s w i=some (!e i) := (hmark w i (!e i)).mpr (by simpa using h)
    have H := (Finset.mem_filter.mp he).2 i (!e i) hx'
    cases hi : e i <;> simp [hi] at H
  have hr := shared_choice_red R outside pick C sym irr h9 h7 hI hnot hhit w z hn
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)
  refine ⟨hr,?_⟩
  intro i
  cases hiw : s w i with
  | none => exact Or.inl rfl
  | some b =>
    cases hiz : s z i with
    | none => exact Or.inr rfl
    | some c =>
      have hh : b=c := (hw i b hiw).symm.trans (hz i c hiz)
      subst c
      exact False.elim (tri (outside w) (outside z) (endpt (i,!b)) hr
        ((hmark z i b).mp hiz)
        ((sym _ _).mp ((hmark w i b).mp hiw)))

#print axioms actual_matching_choices_shared
end R39Appendix

namespace R39Appendix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (R : V → V → Prop) [DecidableRel R]

/-- The actual §4 deficit rule used by both P5 and P6 reductions.
All vertices of F and P are kept in their real sets, and β is the
same fixed black endpoint, not a newly picked completion vertex. -/
theorem actual_support_no_deficit (beta : V) (F P : Finset V)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ¬R beta beta)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (hP : P.card=7)
    (hd : Disjoint F P) (hbF : beta∉F) (hbP : beta∉P)
    (hF : ∀ a∈F, ∀ b∈F, ¬R a b) (hPi : ∀ a∈P, ∀ b∈P, ¬R a b)
    (hb : ∀ a∈F∪P, ¬R beta a) :
    F.card ≤ (P.filter (fun y => ∃ x∈F, R y x)).card := by
  let T := P.filter (fun y => ∃ x∈F, R y x)
  let U := P.filter (fun y => ¬∃ x∈F, R y x)
  let S := insert beta (F∪U)
  have hU : U⊆P := Finset.filter_subset _ _
  have hcFU : Disjoint F U := hd.mono_right hU
  have hbn : beta∉F∪U := by
    intro H
    rcases Finset.mem_union.mp H with h|h
    · exact hbF h
    · exact hbP (hU h)
  have hs : S.card=F.card+U.card+1 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem hbn,Finset.card_union_of_disjoint hcFU]
  have hp := Finset.card_filter_add_card_filter_not (s := P) (fun y => ∃ x∈F, R y x)
  rw [hP] at hp
  change T.card+U.card=7 at hp
  change F.card≤T.card
  by_contra! H
  have hc : Fintype.card (Fin 9) ≤ Fintype.card {x : V // x∈S} := by
    rw [Fintype.card_fin,Fintype.card_coe,hs]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  have hS (a b : V) (ha : a∈S) (hbb : b∈S) : ¬ R a b := by
    simp only [S,Finset.mem_insert,Finset.mem_union] at ha hbb
    rcases ha with ha|ha|ha <;> rcases hbb with hbb|hbb|hbb
    all_goals try subst a
    all_goals try subst b
    · exact irr
    · exact hb _ (Finset.mem_union_left _ hbb)
    · exact hb _ (Finset.mem_union_right _ (hU hbb))
    · exact fun h => hb _ (Finset.mem_union_left _ ha) ((sym _ _).mp h)
    · exact hF _ ha _ hbb
    · exact fun h => (Finset.mem_filter.mp hbb).2 ⟨_,ha,(sym _ _).mp h⟩
    · exact fun h => hb _ (Finset.mem_union_right _ (hU ha)) ((sym _ _).mp h)
    · exact fun h => (Finset.mem_filter.mp ha).2 ⟨_,hbb,h⟩
    · exact hPi _ (hU ha) _ (hU hbb)
  obtain ⟨i,j,_,h⟩ := h9 (f.trans ⟨Subtype.val,Subtype.val_injective⟩)
  exact hS _ _ (f i).property (f j).property h

#print axioms actual_support_no_deficit
end R39Appendix

namespace R39Appendix
open R39RootActual R39RootBudget R39CrossActual R39Skeleton
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

/-- b1=3 nonstar case on a named actual realization of the high layer.
Three actual singleton targets are passed in order; their selected
triple supports are drawn from the same graph. -/
theorem actual_nonstar_low_root_select (r : V)
    (sym : ∀ a b, R a b ↔ R b a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (reg : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card=8)
    (hr : ∀ q : RootBlack R r, actualLabel R r q=1 ∨
      actualLabel R r q=2 ∨ actualLabel R r q=3)
    (allhr : ∀ a (z : RootBlack R a), actualLabel R a z≤3)
    (hmu : ∀ p : RootRed R r, 8≤actualSkeleton R r p)
    (p : Fin 3 ↪ RootRed R r)
    (hsl : ∀ i, singleCount R r (p i)=1)
    (s : Shape5) (e : Fin 5 ↪ RootBlack R r)
    (he : ∀ q : RootBlack R r, actualLabel R r q=3 → ∃ i, e i=q)
    (hred : ∀ i j, shapeRel s i j → inside R r (e i) (e j)) :
    ∃ i, actualSkeleton R r (p i)=8 := by
  by_contra! H
  let Q (i : Fin 3) := (privateColumns R r (p i)).filter (fun q => actualLabel R r q=3)
  have h3 (i : Fin 3) : 3≤(Q i).card := by
    change 3≤highCount R r (p i)
    have T := actual_skeleton_formula R r (p i) sym tri reg hr
    have h8 := hmu (p i)
    have hnot := H i
    have hs := hsl i
    omega
  have hSub (i : Fin 3) : ∃ F ⊆ Q i, F.card=3 := Finset.exists_subset_card_eq (h3 i)
  let L (i : Fin 3) := Classical.choose (hSub i)
  have hL (i : Fin 3) : L i⊆Q i ∧ (L i).card=3 := Classical.choose_spec (hSub i)
  have hind (i : Fin 3) (x : RootBlack R r) (hx : x∈L i) (y : RootBlack R r) (hy : y∈L i) :
      ¬inside R r x y := by
    intro h
    have hpx : R (p i).val x.val := (Finset.mem_filter.mp (Finset.mem_filter.mp ((hL i).1 hx)).1).2
    have hpy : R (p i).val y.val := (Finset.mem_filter.mp (Finset.mem_filter.mp ((hL i).1 hy)).1).2
    exact tri (p i).val x.val y.val hpx h ((sym _ _).mp hpy)
  obtain ⟨i,j,hne,heq⟩ := actual_nonstar_pigeonhole s e (inside R r) hred L
    (fun i q hq => he q (Finset.mem_filter.mp ((hL i).1 hq)).2) (fun i => (hL i).2) hind
  have hpne : p i≠p j := fun h => hne (p.injective h)
  have hblack : ¬R (p j).val (p i).val := by
    intro h
    exact tri r (p j).val (p i).val (p j).property h ((sym _ _).mp (p i).property)
  let y : RootBlack R (p i).val := ⟨(p j).val,fun h => hpne (Subtype.ext h.symm),hblack⟩
  let emb : RootBlack R r ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have hn : r∉(L i).map emb := by
    rintro hh
    obtain ⟨q,_,hq⟩ := Finset.mem_map.mp hh
    exact q.property.1 hq
  have hsub : insert r ((L i).map emb) ⊆ redTargets R (p i).val y := by
    intro q hq
    rcases Finset.mem_insert.mp hq with h|h
    · subst q
      simp [redTargets,rootRed,y,(p j).property,(sym r (p i).val).mp (p i).property]
    · obtain ⟨v,hv,hvq⟩ := Finset.mem_map.mp h
      change v.val=q at hvq
      subst q
      have hvi := (Finset.mem_filter.mp (Finset.mem_filter.mp ((hL i).1 hv)).1).2
      have hvj := (Finset.mem_filter.mp (Finset.mem_filter.mp ((hL j).1 (heq ▸ hv))).1).2
      simp [redTargets,rootRed,y,hvi,(sym (p j).val v.val).mp hvj]
  have HH := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hn,Finset.card_map,(hL i).2] at HH
  change 3+1≤actualLabel R (p i).val y at HH
  have HH' := allhr (p i).val y
  omega

#print axioms actual_nonstar_low_root_select
end R39Appendix

namespace R39Appendix
open R39RootBudget R39CrossActual R39Skeleton
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

/-- In the five-point star all three targets of the actual center
are private, and each gives a true incident eight-edge skeleton. -/
theorem actual_star_center_private_eight (r : V) (h : RootBlack R r)
    (sym : ∀ a b, R a b ↔ R b a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (reg : ∀ x : V, (Finset.univ.filter (fun y : V => R y x)).card=8)
    (hr : ∀ q : RootBlack R r, actualLabel R r q=1 ∨
      actualLabel R r q=2 ∨ actualLabel R r q=3)
    (h3 : actualLabel R r h=3)
    (center : ∀ q : RootBlack R r, actualLabel R r q=3 → q≠h → R h.val q.val)
    (hmu : ∀ p : RootRed R r, 8≤actualSkeleton R r p)
    (p : RootRed R r) (hp : R p.val h.val) :
    highCount R r p=1 ∧ actualSkeleton R r p=8 ∧ singleCount R r p=0 := by
  let Q := (privateColumns R r p).filter (fun q => actualLabel R r q=3)
  have hQ : Q={h} := by
    ext q
    simp only [Q,Finset.mem_filter,privateColumns,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · rintro ⟨hq,H⟩
      by_contra hne
      exact tri p.val h.val q.val hp (center q H hne) ((sym _ _).mp hq)
    · rintro rfl
      exact ⟨hp,h3⟩
  have H1 : highCount R r p=1 := by
    change Q.card=1
    simp [hQ]
  have H := actual_skeleton_formula R r p sym tri reg hr
  have H8 := hmu p
  exact ⟨H1,by omega,by omega⟩

#print axioms actual_star_center_private_eight
end R39Appendix
