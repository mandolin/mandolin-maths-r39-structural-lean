module
public import R39P56RootEntry
@[expose] public section


namespace R39P56Singleton
open R39P56Root R39P56Rows R39P56Tags
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

def label (u x : V) : ℕ := ((Finset.univ.filter (R u)).filter (R x)).card
def singleLayer (u : V) := Finset.univ.filter (fun x => x≠u ∧ ¬R u x ∧ label R u x=1)
def qSet (u v c : V) := (resid R u v).filter (fun x => ¬R c x ∧ (tag R (left R u c) x).card=1)

theorem label_split (u c x : V) (hUC : R u c) :
    label R u x=(tag R (left R u c) x).card+(if R x c then 1 else 0) := by
  classical
  let N := (Finset.univ.filter (R u)).filter (R x)
  let T := tag R (left R u c) x
  have hn : c∉T := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  by_cases hr : R x c
  · have H : N=insert c T := by
      ext y
      simp only [N,T,tag,left,Finset.mem_filter,Finset.mem_univ,true_and,
        Finset.mem_insert,Finset.mem_erase]
      constructor
      · intro h
        by_cases h' : y=c
        · exact Or.inl h'
        · exact Or.inr ⟨⟨h',h.1⟩,h.2⟩
      · rintro (rfl|⟨⟨_,h₁⟩,h₂⟩)
        · exact ⟨hUC,hr⟩
        · exact ⟨h₁,h₂⟩
    change N.card=T.card+_
    rw [H,Finset.card_insert_of_notMem hn,if_pos hr]
  · have H : N=T := by
      ext y
      simp only [N,T,tag,left,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase]
      constructor
      · intro ⟨h₁,h₂⟩
        exact ⟨⟨fun h => hr (h ▸ h₂),h₁⟩,h₂⟩
      · rintro ⟨⟨_,h₁⟩,h₂⟩
        exact ⟨h₁,h₂⟩
    change N.card=T.card+_
    rw [H,if_neg hr,Nat.add_zero]

theorem actual_q_eq_layer (u v c : V)
    (hne : u≠v) (hab : ¬R u v)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (hUC : R u c) (hVC : R v c)
    (uniq : ∀ x, R u x → R v x → x=c)
    (hpos : ∀ x∈resid R u v, 1≤(tag R (left R u c) x).card) :
    (singleLayer R u).card = 1+(((singleLayer R u).filter (R v)).card)+(qSet R u v c).card := by
  classical
  let S := singleLayer R u
  let D := S.filter (R v)
  let Q := qSet R u v c
  have hVlabel : label R u v=1 := by
    have he : (Finset.univ.filter (R u)).filter (R v) = {c} := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact ⟨fun h => uniq _ h.1 h.2,by rintro rfl; exact ⟨hUC,hVC⟩⟩
    rw [label,he,Finset.card_singleton]
  have hV : v∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne.symm,hab,hVlabel⟩
  have hD : v∉D := fun h => by
    have hh := (Finset.mem_filter.mp h).2
    exact irr v hh 
  have hQ : v∉Q := fun h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.2.1 rfl
  have hdq : Disjoint D Q := by
    apply Finset.disjoint_left.mpr
    intro x hd hq
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.2.2.2
      ((Finset.mem_filter.mp hd).2)
  have he : S=insert v (D∪Q) := by
    ext x
    constructor
    · intro hx
      by_cases h : x=v
      · exact Finset.mem_insert.mpr (Or.inl h)
      by_cases hv : R v x
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,hv⟩)))
      have ⟨_,hxu,hxU,hxL⟩ := Finset.mem_filter.mp hx
      have hz : x∈resid R u v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxu,h,hxU,hv⟩
      have hs := label_split R u c x hUC
      have hlo := hpos x hz
      have hnc : ¬R c x := by
        intro h
        rw [if_pos ((sym _ _).mp h),hxL] at hs
        omega
      have htag : (tag R (left R u c) x).card=1 := by
        rw [if_neg (fun h => hnc ((sym _ _).mp h)),Nat.add_zero] at hs
        exact hs.symm.trans hxL
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,hnc,htag⟩)))
    · intro hx
      rcases Finset.mem_insert.mp hx with rfl|h
      · exact hV
      · rcases Finset.mem_union.mp h with hd|hq
        · exact (Finset.mem_filter.mp hd).1
        · have ⟨hz,hnc,htag⟩ := Finset.mem_filter.mp hq
          have ⟨_,hxu,_,hxU,_⟩ := Finset.mem_filter.mp hz
          have hs := label_split R u c x hUC
          rw [if_neg (fun h => hnc ((sym _ _).mp h)),Nat.add_zero,htag] at hs
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxu,hxU,hs⟩
  have H := congrArg Finset.card he
  rw [Finset.card_insert_of_notMem (by simp [hD,hQ]),Finset.card_union_of_disjoint hdq] at H
  change S.card = 1+D.card+Q.card
  omega

#print axioms label_split
#print axioms actual_q_eq_layer
end R39P56Singleton
namespace R39P56Singleton
open R39P56Root R39P56Rows R39P56Tags
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_X_count_split (u v c : V) :
    ((resid R u v).filter (fun x => (tag R (left R u c) x).card=1)).card =
      ((block R u v c).filter (fun x => (tag R (left R u c) x).card=1)).card+
      (qSet R u v c).card := by
  let S := (resid R u v).filter (fun x => (tag R (left R u c) x).card=1)
  let B := (block R u v c).filter (fun x => (tag R (left R u c) x).card=1)
  let Q := qSet R u v c
  have h : S=B∪Q := by
    ext x
    simp only [S,B,Q,block,qSet,Finset.mem_filter,Finset.mem_union]
    by_cases h : R c x <;> simp_all
  have hd : Disjoint B Q := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_filter.mp hy).2.1 ((Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2)
  exact (congrArg Finset.card h).trans (Finset.card_union_of_disjoint hd)

theorem actual_equation7_qD (u v c : V)
    (hne : u≠v) (hab : ¬R u v)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h36 : Fintype.card V=36) (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (hUC : R u c) (hVC : R v c)
    (uniq : ∀ x, R u x → R v x → x=c)
    (hcap : ∀ x y, x≠y → ¬R x y → (Finset.univ.filter (fun z => R x z ∧ R y z)).card≤3)
    (hFour : ((block R u v c).filter (fun x => (tag R (left R u c) x).card=1)).card=4) :
    let q := (qSet R u v c).card
    let m := R39P56RootEntry.edgeCount R (resid R u v)
    (singleLayer R u).card = 1 + ((singleLayer R u).filter (R v)).card + q ∧
    ((resid R u v).filter (fun x => (tag R (left R u c) x).card=2)).card=m-24-2*q := by
  let q := (qSet R u v c).card
  let m := R39P56RootEntry.edgeCount R (resid R u v)
  have hpos (x : V) (hx : x∈resid R u v) : 1≤(tag R (left R u c) x).card := by
    rcases actual_resid_tag_range R u v c sym irr tri h9 h8 hab hUC hVC uniq hcap x hx with h|h|h <;> omega
  refine ⟨actual_q_eq_layer R u v c hne hab sym irr hUC hVC uniq hpos,?_⟩
  have hX := actual_X_count_split R u v c
  rw [hFour] at hX
  exact actual_double_inventory_eq R u v c hne hab sym irr tri h36 h8 h9 hUC hVC uniq hcap m q
    (R39P56RootEntry.edges_twice R _ sym irr) hX

#print axioms actual_X_count_split
#print axioms actual_equation7_qD
end R39P56Singleton
namespace R39P56Singleton
open R39P56Root R39P56Rows R39P56Tags
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

/-- The original §4 bound uses the actual companion's row margin, not
an assumed upper bound on the edge count of the common-black domain. -/
theorem actual_q_le_two_of_beta_margin (u v c : V)
    (hne : u≠v) (hab : ¬R u v)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (hUC : R u c) (hVC : R v c)
    (uniq : ∀ x, R u x → R v x → x=c)
    (hpos : ∀ x∈resid R u v, 1≤(tag R (left R u c) x).card)
    (d3 E : ℕ)
    (hmargin : E + ((singleLayer R u).filter (R v)).card = d3+1)
    (hbudget : E+2*(singleLayer R u).card≤8) :
    (qSet R u v c).card≤2 := by
  have hq := actual_q_eq_layer R u v c hne hab sym irr hUC hVC uniq hpos
  omega

#print axioms actual_q_le_two_of_beta_margin
end R39P56Singleton
namespace R39P56Singleton
open R39P56Root R39P56Rows R39P56Tags
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_reverse_ones_are_six_rows (u v c : V)
    (sym : ∀ a b, R a b ↔ R b a) (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (hUC : R u c) (hVC : R v c) (hUV : ¬R u v)
    (uniq : ∀ x, R u x → R v x → x=c) :
    (singleLayer R v).filter (R u) =
      (left R u c).filter (fun x => ((resid R u v).filter (R x)).card=6) := by
  ext x
  have local_eq (hx : x∈left R u c) :
      label R v x=1 ↔ ((resid R u v).filter (R x)).card=6 := by
    have hr := left_actual_row R u v c x sym tri (h8 x) hUC hUV uniq hx
    have h := label_split R v c x hVC
    have hxu := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
    have hnc : ¬R x c := fun h => tri _ _ _ hxu h ((sym _ _).mp hUC)
    rw [if_neg hnc,Nat.add_zero] at h
    change label R v x=((right R v c).filter (R x)).card at h
    rw [h]
    omega
  constructor
  · intro h
    obtain ⟨hs,hxu⟩ := Finset.mem_filter.mp h
    obtain ⟨_,hxv,hvblack,hlen⟩ := Finset.mem_filter.mp hs
    have hxc : x≠c := fun h => hvblack (h.symm ▸ hVC)
    have hxL : x∈left R u c := Finset.mem_erase.mpr ⟨hxc,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxu⟩⟩
    exact Finset.mem_filter.mpr ⟨hxL,(local_eq hxL).mp hlen⟩
  · intro h
    obtain ⟨hx,hLen⟩ := Finset.mem_filter.mp h
    have ⟨hxc,hxu⟩ := Finset.mem_erase.mp hx
    have hu := (Finset.mem_filter.mp hxu).2
    have hnv : x≠v := fun h => hUV (h ▸ hu)
    have hb : ¬R v x := fun h => hxc (uniq _ hu h)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hnv,hb,(local_eq hx).mpr hLen⟩,hu⟩

theorem actual_reverse_six_rows_force_no_U_single (u v c : V)
    (hne : v≠u) (hVU : ¬R v u)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (hUC : R u c) (hVC : R v c)
    (uniq : ∀ x, R u x → R v x → x=c)
    (hpos : ∀ x∈resid R v u, 1≤(tag R (left R v c) x).card)
    (hb : (singleLayer R v).card≤3)
    (hrows : 2≤((left R u c).filter (fun x => ((resid R u v).filter (R x)).card=6)).card) :
    (qSet R v u c).card=0 ∧ (singleLayer R v).card=3 ∧
    ((left R u c).filter (fun x => ((resid R u v).filter (R x)).card=6)).card=2 := by
  have H := actual_q_eq_layer R v u c hne hVU sym irr hVC hUC (fun x hx hy => uniq x hy hx) hpos
  have h := actual_reverse_ones_are_six_rows R u v c sym tri h8 hUC hVC
    (fun h => hVU ((sym _ _).mp h)) uniq
  rw [h] at H
  omega

#print axioms actual_reverse_ones_are_six_rows
#print axioms actual_reverse_six_rows_force_no_U_single
end R39P56Singleton
