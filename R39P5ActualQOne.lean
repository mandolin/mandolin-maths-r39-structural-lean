module
public import R39P5Q1Case
@[expose] public section

namespace R39DoubleLedger
open R39P56Tags R39P56Support R39P56Root R39P56Singleton R39SelectedRoot
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_p5_q1_impossible (u v : V) (C : ActualP5Capacity R u v)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8) (huv : R u v)
    (hcap : ∀ a b, a≠b → ¬R a b → (Finset.univ.filter (fun x => R a x ∧ R b x)).card≤3)
    (hD : 11≤(doubles R (left R u v) (resid R u C.z)).card)
    (hq : (qSet R u C.z v).card=1) : False := by
  classical
  let p := C.E (C.p,false)
  let q := C.E (C.q,false)
  let t := C.E (C.t,false)
  let P := left R u v
  let Z := resid R u C.z
  obtain ⟨r,hhr⟩ := Finset.card_eq_one.mp hq
  have hr : r∈qSet R u C.z v := by simp [hhr]
  obtain ⟨c,tc⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hr).2.2
  have cc := actual_p5_U_tag_in_path R C r c hr tc
  change c∈({p,q,t}:Finset V) at cc
  simp only [Finset.mem_insert,Finset.mem_singleton] at cc
  obtain ⟨npq,npt,nqt⟩ := actual_p5_path_labels_distinct R C
  change p≠q at npq
  change p≠t at npt
  change q≠t at nqt
  have mem (x : V) : x∈P \ targets R P Z ↔ (x=p ∨ x=q ∨ x=t) ∧ x≠c := by
    rw [actual_p5_missing_iff_path_not_U R C x]
    change x∈({p,q,t}:Finset V) ∧ ¬(∃ r∈qSet R u C.z v, tag R (left R u v) r={x}) ↔ _
    simp [hhr,tc,eq_comm]
  have xi : C.E (some C.i,true)∈block R u C.z v := (C.T _).mpr ⟨C.i,rfl⟩
  have xj : C.E (some C.j,true)∈block R u C.z v := (C.T _).mpr ⟨C.j,rfl⟩
  rcases cc with H|H|H
  · have M : P \ targets R P Z={q,t} := by
      ext x
      rw [mem,H]
      simp only [Finset.mem_insert,Finset.mem_singleton]
      grind
    exact actual_p5_q1_case R u v C sym tri irr h8 huv hcap r p q t nqt hhr
      (tc.trans (congrArg (fun x => ({x}:Finset V)) H)) M hD (Or.inl ⟨_,xj,C.double2⟩)
  · have M : P \ targets R P Z={p,t} := by
      ext x
      rw [mem,H]
      simp only [Finset.mem_insert,Finset.mem_singleton]
      grind
    exact actual_p5_q1_case R u v C sym tri irr h8 huv hcap r q p t npt hhr
      (tc.trans (congrArg (fun x => ({x}:Finset V)) H)) M hD
      (Or.inr ⟨⟨_,xi,C.double1⟩,⟨_,xj,C.double2.trans (Finset.pair_comm _ _)⟩⟩)
  · have M : P \ targets R P Z={p,q} := by
      ext x
      rw [mem,H]
      simp only [Finset.mem_insert,Finset.mem_singleton]
      grind
    exact actual_p5_q1_case R u v C sym tri irr h8 huv hcap r t p q npq hhr
      (tc.trans (congrArg (fun x => ({x}:Finset V)) H)) M hD (Or.inl ⟨_,xi,C.double1⟩)

#print axioms actual_p5_q1_impossible
end R39DoubleLedger
