module
public import R39P56Root
@[expose] public section


namespace R39P56Rows
open R39P56Root R39P56Tags
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem root_partition (u v c x : V) (uniq : ∀ x, R u x → R v x → x=c) :
    x=u ∨ x=v ∨ x=c ∨ x∈left R u c ∨ x∈right R v c ∨ x∈resid R u v := by
  by_cases hu : x=u
  · exact Or.inl hu
  by_cases hv : x=v
  · exact Or.inr (Or.inl hv)
  by_cases hc : x=c
  · exact Or.inr (Or.inr (Or.inl hc))
  by_cases hr : R u x
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [left,hc,hr]))))
  by_cases hs : R v x
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [right,hc,hs])))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simp [resid,hu,hv,hr,hs])))))

theorem left_actual_row (u v c x : V)
    (sym : ∀ a b, R a b ↔ R b a) (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h8 : (Finset.univ.filter (R x)).card=8)
    (hUC : R u c) (hUV : ¬R u v)
    (uniq : ∀ x, R u x → R v x → x=c)
    (hx : x∈left R u c) :
    ((right R v c).filter (R x)).card+((resid R u v).filter (R x)).card=7 := by
  classical
  let Q := (right R v c).filter (R x)
  let Z := (resid R u v).filter (R x)
  have ⟨hxc,hxu⟩ : x≠c ∧ R u x := by simpa [left] using hx
  have hnv : ¬R v x := fun h => hxc (uniq _ hxu h)
  have hN : Finset.univ.filter (R x) = insert u (Q∪Z) := by
    ext y
    simp only [Q,Z,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_union]
    constructor
    · intro h
      rcases root_partition R u v c y uniq with rfl|rfl|rfl|hP|hQ|hZ
      · exact Or.inl rfl
      · exact (hnv ((sym _ _).mp h)).elim
      · exact (tri _ _ _ hxu h ((sym _ _).mp hUC)).elim
      · have hh : R u y := (Finset.mem_filter.mp (Finset.mem_erase.mp hP).2).2
        exact (tri _ _ _ hxu h ((sym _ _).mp hh)).elim
      · exact Or.inr (Or.inl ⟨hQ,h⟩)
      · exact Or.inr (Or.inr ⟨hZ,h⟩)
    · rintro (rfl|⟨_,h⟩|⟨_,h⟩)
      · exact (sym _ _).mp hxu
      · exact h
      · exact h
  have hdisj : Disjoint Q Z := by
    apply Finset.disjoint_left.mpr
    intro y hQ hZ
    have h1 : R v y := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hQ).1).2).2
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hZ).1).2.2.2.2 h1
  have huQ : u∉Q := by
    intro hQ
    have h := (Finset.mem_filter.mp hQ).1
    have hn : R v u := (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2
    exact hUV ((sym _ _).mp hn)
  have huZ : u∉Z := fun h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.1 rfl
  have hs := h8
  rw [hN,Finset.card_insert_of_notMem (by simp [huQ,huZ]),Finset.card_union_of_disjoint hdisj] at hs
  change Q.card+Z.card=7
  omega

#print axioms root_partition
#print axioms left_actual_row
end R39P56Rows
namespace R39P56Rows
open R39P56Root R39P56Tags
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem resid_actual_row (u v c x : V)
    (sym : ∀ a b, R a b ↔ R b a)
    (h8 : (Finset.univ.filter (R x)).card=8)
    (hUC : R u c)
    (uniq : ∀ x, R u x → R v x → x=c)
    (hx : x∈resid R u v) :
    ((left R u c).filter (R x)).card+((right R v c).filter (R x)).card+
      ((resid R u v).filter (R x)).card+(if R x c then 1 else 0)=8 := by
  classical
  let P := (left R u c).filter (R x)
  let Q := (right R v c).filter (R x)
  let Z := (resid R u v).filter (R x)
  have hpq : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro z hp hq
    have ⟨hn,hu⟩ : z≠c ∧ R u z := by simpa [left] using (Finset.mem_filter.mp hp).1
    have hv : R v z := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).2).2
    exact hn (uniq z hu hv)
  have hpz : Disjoint P Z := by
    apply Finset.disjoint_left.mpr
    intro z hp hz
    have h : ¬R u z := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2.2.2.1
    have hh : z≠c ∧ R u z := by simpa [left] using (Finset.mem_filter.mp hp).1
    exact h hh.2
  have hqz : Disjoint Q Z := by
    apply Finset.disjoint_left.mpr
    intro z hq hz
    have h : ¬R v z := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2.2.2.2
    have hh : z≠c ∧ R v z := by simpa [right] using (Finset.mem_filter.mp hq).1
    exact h hh.2
  have hcz : c∉(P∪Q)∪Z := by
    intro H
    rcases Finset.mem_union.mp H with h|h
    · rcases Finset.mem_union.mp h with hp|hq
      · exact (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).1 rfl
      · exact (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).1 rfl
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.2.2.1 hUC
  have hd : Disjoint (P∪Q) Z := by simp [Finset.disjoint_union_left,hpz,hqz]
  have hc : ((P∪Q)∪Z).card=P.card+Q.card+Z.card := by
    rw [Finset.card_union_of_disjoint hd,Finset.card_union_of_disjoint hpq]
  have hxu := (Finset.mem_filter.mp hx).2.2.2.1
  have hxv := (Finset.mem_filter.mp hx).2.2.2.2
  have hSet : Finset.univ.filter (R x) = if R x c then insert c ((P∪Q)∪Z) else ((P∪Q)∪Z) := by
    ext y
    simp only [P,Q,Z,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases h : R x c
    · simp only [if_pos h,Finset.mem_insert,Finset.mem_union,Finset.mem_filter]
      constructor
      · intro hy
        rcases root_partition R u v c y uniq with rfl|rfl|rfl|hP|hQ|hZ
        · exact (hxu ((sym _ _).mp hy)).elim
        · exact (hxv ((sym _ _).mp hy)).elim
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inl ⟨hP,hy⟩))
        · exact Or.inr (Or.inl (Or.inr ⟨hQ,hy⟩))
        · exact Or.inr (Or.inr ⟨hZ,hy⟩)
      · rintro (rfl|((⟨_,hy⟩|⟨_,hy⟩)|⟨_,hy⟩)) <;> assumption
    · simp only [if_neg h,Finset.mem_union,Finset.mem_filter]
      constructor
      · intro hy
        rcases root_partition R u v c y uniq with rfl|rfl|rfl|hP|hQ|hZ
        · exact (hxu ((sym _ _).mp hy)).elim
        · exact (hxv ((sym _ _).mp hy)).elim
        · exact (h hy).elim
        · exact Or.inl (Or.inl ⟨hP,hy⟩)
        · exact Or.inl (Or.inr ⟨hQ,hy⟩)
        · exact Or.inr ⟨hZ,hy⟩
      · rintro ((⟨_,hy⟩|⟨_,hy⟩)|⟨_,hy⟩) <;> assumption
  have HH := h8
  rw [hSet] at HH
  change P.card+Q.card+Z.card+(if R x c then 1 else 0)=8
  by_cases h : R x c
  · rw [if_pos h,Finset.card_insert_of_notMem hcz,hc] at HH
    simpa only [if_pos h] using HH
  · rw [if_neg h,hc] at HH
    simpa only [if_neg h,Nat.add_zero] using HH

#print axioms resid_actual_row
end R39P56Rows
namespace R39P56Rows
open R39P56Root R39P56Tags
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

def paired (A B : Finset V) : ℕ := ∑ x∈A,(B.filter (R x)).card

theorem paired_symm (sym : ∀ a b, R a b ↔ R b a) (A B : Finset V) :
    paired R A B=paired R B A := by
  simp only [paired,Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  by_cases h : R b a
  · rw [if_pos h,if_pos ((sym _ _).mp h)]
  · rw [if_neg h,if_neg (fun h' => h ((sym _ _).mp h'))]

theorem actual_root_edge_ledger (u v c : V)
    (hne : u≠v) (hab : ¬R u v)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h36 : Fintype.card V=36) (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (hUC : R u c) (hVC : R v c)
    (uniq : ∀ x, R u x → R v x → x=c)
    (m : ℕ) (hm : paired R (resid R u v) (resid R u v)=2*m) :
    paired R (left R u c) (right R v c)+24=m ∧
      paired R (resid R u v) (left R u c)+m=73 := by
  classical
  let P := left R u c
  let Q := right R v c
  let Z := resid R u v
  have hp : P.card=7 := by
    have h := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hUC⟩)
    change P.card+1=_ at h
    rw [h8] at h
    omega
  have hq : Q.card=7 := by
    have h := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hVC⟩)
    change Q.card+1=_ at h
    rw [h8] at h
    omega
  have hz : Z.card=19 :=
    actual_resid_nineteen R u v c hne hab sym irr h36 h8 hUC hVC uniq
  have hT : (block R u v c).card=6 := (actual_single_root_T_exact R u v c hne sym tri h8 hUC hVC).1
  have hPU : paired R P Q + paired R P Z=49 := by
    simp only [paired,←Finset.sum_add_distrib]
    have hh : (∑ p∈P, ((Q.filter (R p)).card+(Z.filter (R p)).card))=∑ _p∈P,(7:ℕ) :=
      Finset.sum_congr rfl (fun p hp => left_actual_row R u v c p sym tri (h8 p) hUC hab uniq hp)
    rw [hh,Finset.sum_const,hp]
    decide
  have hZsym : resid R v u=Z := by
    ext x
    simp only [Z,resid,Finset.mem_filter,Finset.mem_univ,true_and]
    tauto
  have hQU : paired R Q P + paired R Q Z=49 := by
    simp only [paired,←Finset.sum_add_distrib]
    have hh : (∑ q∈Q, ((P.filter (R q)).card+(Z.filter (R q)).card))=∑ _q∈Q,(7:ℕ) := by
      apply Finset.sum_congr rfl
      intro q hq
      have h := left_actual_row R v u c q sym tri (h8 q) hVC
        (fun h => hab ((sym _ _).mp h)) (fun x hx hy => uniq x hy hx) hq
      rwa [hZsym] at h
    rw [hh,Finset.sum_const,hq]
    decide
  have hOut : (∑ z∈Z, if R z c then (1:ℕ) else 0)=6 := by
    simp_rw [sym _ c]
    rw [← Finset.card_filter]
    exact hT
  have hZU : paired R Z P + paired R Z Q + paired R Z Z + 6=152 := by
    rw [←hOut]
    simp only [paired,←Finset.sum_add_distrib]
    have hh : (∑ z∈Z, ((P.filter (R z)).card+(Q.filter (R z)).card+
         (Z.filter (R z)).card+(if R z c then 1 else 0)))=∑ _z∈Z,(8:ℕ) :=
      Finset.sum_congr rfl (fun z hz' => resid_actual_row R u v c z sym (h8 z) hUC uniq hz')
    rw [hh,Finset.sum_const,hz]
    decide
  rw [paired_symm R sym Q P] at hQU
  rw [paired_symm R sym P Z] at hPU
  rw [paired_symm R sym Q Z] at hQU
  change paired R Z Z=2*m at hm
  change paired R P Q+24=m ∧ paired R Z P+m=73
  omega

#print axioms paired_symm
#print axioms actual_root_edge_ledger
end R39P56Rows
namespace R39P56Rows
open R39P56Root R39P56Tags R39P56Support
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_resid_tag_range (u v c : V)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (hab : ¬R u v) (hUC : R u c) (hVC : R v c)
    (uniq : ∀ x, R u x → R v x → x=c)
    (hcap : ∀ x y, x≠y → ¬R x y → (Finset.univ.filter (fun z => R x z ∧ R y z)).card≤3)
    (x : V) (hx : x∈resid R u v) :
    (tag R (left R u c) x).card=1 ∨ (tag R (left R u c) x).card=2 ∨
      (tag R (left R u c) x).card=3 := by
  let P := left R u c
  let Z := resid R u v
  have S : Setup R P Z v := actual_single_root_setup R u v c sym irr tri h9 h8 hab hUC hVC uniq
  have hd : Disjoint ({x} : Finset V) P := by
    apply Finset.disjoint_left.mpr
    intro y hy hp
    have h : y=x := Finset.mem_singleton.mp hy
    exact Finset.disjoint_left.mp S.disj hx (h ▸ hp)
  have hbn : v∉({x} : Finset V) := by
    exact fun h => S.betaZ ((Finset.mem_singleton.mp h).symm ▸ hx)
  have hmin := actual_label_union_ge R v {x} P sym (irr _) h9 S.p7 hd hbn S.betaP
    (by intro a ha b hb; rw [Finset.mem_singleton.mp ha,Finset.mem_singleton.mp hb]; exact irr _)
    S.pBlack (by
      intro a ha
      apply S.betaBlack
      rcases Finset.mem_union.mp ha with h|h
      · exact Finset.mem_union_left _ ((Finset.mem_singleton.mp h).symm ▸ hx)
      · exact Finset.mem_union_right _ h)
  simp only [Finset.card_singleton,Finset.singleton_biUnion] at hmin
  have hs : tag R P x ⊆ Finset.univ.filter (fun z => R u z ∧ R x z) := by
    intro z hz
    obtain ⟨hP,hxR⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (Finset.mem_erase.mp hP).2).2,hxR⟩
  have hcap' := (Finset.card_le_card hs).trans
    (hcap u x (Finset.mem_filter.mp hx).2.1.symm (Finset.mem_filter.mp hx).2.2.2.1)
  change (tag R P x).card=1 ∨ (tag R P x).card=2 ∨ (tag R P x).card=3
  omega

theorem actual_double_inventory_eq (u v c : V)
    (hne : u≠v) (hab : ¬R u v)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h36 : Fintype.card V=36) (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (hUC : R u c) (hVC : R v c)
    (uniq : ∀ x, R u x → R v x → x=c)
    (hcap : ∀ x y, x≠y → ¬R x y → (Finset.univ.filter (fun z => R x z ∧ R y z)).card≤3)
    (m q : ℕ) (hm : paired R (resid R u v) (resid R u v)=2*m)
    (hX : ((resid R u v).filter (fun w => (tag R (left R u c) w).card=1)).card=4+q) :
    ((resid R u v).filter (fun w => (tag R (left R u c) w).card=2)).card=m-24-2*q := by
  have H := (actual_root_edge_ledger R u v c hne hab sym irr tri h36 h8 hUC hVC uniq m hm).2
  exact actual_double_inventory_from_row_total R _ _ m q
    (actual_resid_nineteen R u v c hne hab sym irr h36 h8 hUC hVC uniq)
    (actual_resid_tag_range R u v c sym irr tri h9 h8 hab hUC hVC uniq hcap)
    hX H

#print axioms actual_resid_tag_range
#print axioms actual_double_inventory_eq
end R39P56Rows
