module
public import R39Q2MissingCenter
public import R39P6MissingTForce
@[expose] public section

namespace R39DoubleLedger
open scoped Classical
open R39P56Tags R39P56Support R39P56Root R39P56Singleton R39SelectedRoot
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_p6_ten_missing_t (u v : V) (C : ActualP6Capacity R u v)
    (hT : ∀ x∈block R u C.z v, ∀ y∈block R u C.z v, ¬R x y)
    (r s p q b : V) (nrs : r≠s) (npq : p≠q)
    (hQ : qSet R u C.z v={r,s}) (tr : tag R (left R u v) r={p}) (ts : tag R (left R u v) s={q})
    (hB : left R u v \ targets R (left R u v) (resid R u C.z)={b})
    (ht : R39ActualTenDouble.Template (q2Leaves R u C.z v) (q2Wings R u C.z v p)
      (q2Wings R u C.z v q) (q2LeafSupport R u C.z v b)
      (decide (HasDouble R (left R u v) (resid R u C.z) p q))
      (decide (HasDouble R (left R u v) (resid R u C.z) b p))
      (decide (HasDouble R (left R u v) (resid R u C.z) b q))) :
    b=C.E (none,false) ∧
      ((p=C.E (some C.k,false) ∧ q=C.E (some C.j,false)) ∨
        (q=C.E (some C.k,false) ∧ p=C.E (some C.j,false))) := by
  classical
  let P := left R u v
  let Z := resid R u C.z
  let T := block R u C.z v
  let S : Setup R P Z C.z := C.setup
  let t := C.E (none,false)
  let j := C.E (some C.j,false)
  let k := C.E (some C.k,false)
  let y := C.E (some C.k,true)
  have yT : y∈T := (C.T _).mpr ⟨C.k,rfl⟩
  have ty : tag R P y={j,k} := C.double2
  have bz : b∈P \ targets R P Z := by rw [hB]; simp
  have bn := (Finset.mem_sdiff.mp bz).2
  have hR : r∈qSet R u C.z v := by rw [hQ]; simp
  have hS : s∈qSet R u C.z v := by rw [hQ]; simp
  have hW : (q2Leaves R u C.z v).card=4 := actual_capacity_T_four R u v C
  have target (x a : V) (hx : x∈qSet R u C.z v) (tx : tag R P x={a}) : a∈targets R P Z := by
    have H : a∈tag R P x := by simp [tx]
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp H).1,x,(Finset.mem_filter.mp hx).1,tx⟩
  have hp := target r p hR tr
  have hq := target s q hS ts
  have bp : b≠p := fun e => bn (e.symm ▸ hp)
  have bq : b≠q := fun e => bn (e.symm ▸ hq)
  have p3 : p=j ∨ p=k ∨ p=t := by
    rcases actual_p6_q_targets R u v C hR with h|h|h
    · exact Or.inl (Finset.singleton_inj.mp (tr.symm.trans h))
    · exact Or.inr (Or.inl (Finset.singleton_inj.mp (tr.symm.trans h)))
    · exact Or.inr (Or.inr (Finset.singleton_inj.mp (tr.symm.trans h)))
  have q3 : q=j ∨ q=k ∨ q=t := by
    rcases actual_p6_q_targets R u v C hS with h|h|h
    · exact Or.inl (Finset.singleton_inj.mp (ts.symm.trans h))
    · exact Or.inr (Or.inl (Finset.singleton_inj.mp (ts.symm.trans h)))
    · exact Or.inr (Or.inr (Finset.singleton_inj.mp (ts.symm.trans h)))
  have b3 : b=t ∨ b=j ∨ b=k := by
    obtain ⟨i,hi⟩ := (C.left b).mp (Finset.mem_sdiff.mp bz).1
    cases i with
    | none => exact Or.inl hi.symm
    | some i =>
      by_cases ij : i=C.j
      · exact Or.inr (Or.inl (by subst i; exact hi.symm))
      by_cases ik : i=C.k
      · exact Or.inr (Or.inr (by subst i; exact hi.symm))
      have tx := C.singles i ij ik
      have xx : C.E (some i,true)∈Z := (Finset.mem_filter.mp ((C.T _).mpr ⟨i,rfl⟩)).1
      exact (bn (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp bz).1,C.E (some i,true),xx,
        tx.trans (congrArg (fun v => ({v}:Finset V)) hi)⟩)).elim
  have impossibleP (H : tag R P y={b,p}) : False := by
    have HS : HasDouble R P Z b p := ⟨y,(Finset.mem_filter.mp yT).1,H⟩
    exact actual_ten_T_center_impossible R u C.z v r p q b y S hW hT bn hR tr yT H _ _ _ ht (decide_eq_true HS)
  have impossibleQ (H : tag R P y={b,q}) : False := by
    have HS : HasDouble R P Z b q := ⟨y,(Finset.mem_filter.mp yT).1,H⟩
    exact actual_ten_T_center_impossible R u C.z v s q p b y S hW hT bn hS ts yT H _ _ _
      (actual_ten_template_symm _ _ _ _ _ _ _ ht) (decide_eq_true HS)
  have bj : b≠j := by
    intro e
    rcases p3 with H|H|H
    · exact bp (e.trans H.symm)
    · exact impossibleP (ty.trans (congrArg₂ (fun a b => ({a,b}:Finset V)) e.symm H.symm))
    · rcases q3 with K|K|K
      · exact bq (e.trans K.symm)
      · exact impossibleQ (ty.trans (congrArg₂ (fun a b => ({a,b}:Finset V)) e.symm K.symm))
      · exact npq (H.trans K.symm)
  have bk : b≠k := by
    intro e
    rcases p3 with H|H|H
    · exact impossibleP ((ty.trans (Finset.pair_comm _ _)).trans
        (congrArg₂ (fun a b => ({a,b}:Finset V)) e.symm H.symm))
    · exact bp (e.trans H.symm)
    · rcases q3 with K|K|K
      · exact impossibleQ ((ty.trans (Finset.pair_comm _ _)).trans
          (congrArg₂ (fun a b => ({a,b}:Finset V)) e.symm K.symm))
      · exact bq (e.trans K.symm)
      · exact npq (H.trans K.symm)
  have bt : b=t := b3.elim id (fun H => H.elim (fun E => (bj E).elim) (fun E => (bk E).elim))
  refine ⟨bt,?_⟩
  change (p=k ∧ q=j) ∨ (q=k ∧ p=j)
  grind

#print axioms actual_p6_ten_missing_t
end R39DoubleLedger


