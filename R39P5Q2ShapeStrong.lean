module
public import R39P5CapacityParts
public import R39P5PathTargets
@[expose] public section

namespace R39DoubleLedger
open R39P56Tags R39P56Support R39P56Root R39P56Singleton R39SelectedRoot
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_p5_q2_shape_strong (u v : V) (C : ActualP5Capacity R u v)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8) (huv : R u v)
    (hcap : ∀ a b, a≠b → ¬R a b → (Finset.univ.filter (fun x => R a x ∧ R b x)).card≤3)
    (hQ : (qSet R u C.z v).card=2) :
    let P := left R u v
    let Z := resid R u C.z
    let T := block R u C.z v
    ∃ r s p q m : V,
    r≠s ∧ p≠q ∧ qSet R u C.z v={r,s} ∧ tag R P r={p} ∧ tag R P s={q} ∧
      P \ targets R P Z={m} ∧ (∃ y∈T, tag R P y={m,p}) ∧
      ((∃ y∈T, tag R P y={m,q}) ∨ ∃ d∈T, tag R P d={p,q}) := by
  classical
  dsimp only
  let P := left R u v
  let Z := resid R u C.z
  let T := block R u C.z v
  let a := C.E (C.p,false)
  let b := C.E (C.q,false)
  let c := C.E (C.t,false)
  let i := C.E (some C.i,true)
  let j := C.E (some C.j,true)
  have iT : i∈T := (C.T _).mpr ⟨C.i,rfl⟩
  have jT : j∈T := (C.T _).mpr ⟨C.j,rfl⟩
  have ti : tag R P i={a,b} := C.double1
  have tj : tag R P j={b,c} := C.double2
  obtain ⟨r,s,nrs,hq⟩ := Finset.card_eq_two.mp hQ
  have hr : r∈qSet R u C.z v := by simp [hq]
  have hs : s∈qSet R u C.z v := by simp [hq]
  obtain ⟨p,tp⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hr).2.2
  obtain ⟨q,tq⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hs).2.2
  have S := C.setup
  have npq : p≠q := by
    intro E
    subst q
    exact nrs (real_singleton_tag_injective R S r s p (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hs).1 tp tq)
  have Path (x d : V) (hx : x∈qSet R u C.z v) (tx : tag R P x={d}) : d=a ∨ d=b ∨ d=c := by
    have H := actual_p5_U_tag_in_path R C x d hx tx
    change d∈({a,b,c}:Finset V) at H
    simpa only [Finset.mem_insert,Finset.mem_singleton] using H
  have pp := Path r p hr tp
  have qq := Path s q hs tq
  have hM : (P \ targets R P Z).card=1 := by
    have H := (actual_p5_capacity_parts R u v C sym irr tri h8 huv hcap).2.2.1
    rw [hQ] at H
    exact H
  obtain ⟨m,hm⟩ := Finset.card_eq_one.mp hM
  have md := (actual_p5_missing_iff_path_not_U R C m).mp (show m∈P \ targets R P Z by rw [hm]; simp)
  have m3 : m=a ∨ m=b ∨ m=c := by
    have H := md.1
    change m∈({a,b,c}:Finset V) at H
    simpa only [Finset.mem_insert,Finset.mem_singleton] using H
  have mp : m≠p := fun h => md.2 ⟨r,hr,tp.trans (congrArg (fun x => ({x}:Finset V)) h.symm)⟩
  have mq : m≠q := fun h => md.2 ⟨s,hs,tq.trans (congrArg (fun x => ({x}:Finset V)) h.symm)⟩
  have order : (m=b ∧ ((p=a ∧ q=c) ∨ (p=c ∧ q=a))) ∨
      (m=a ∧ ((p=b ∧ q=c) ∨ (p=c ∧ q=b))) ∨
      (m=c ∧ ((p=b ∧ q=a) ∨ (p=a ∧ q=b))) := by grind
  have make (m p q r s : V) (h : r≠s) (hh : p≠q)
      (hq : qSet R u C.z v={r,s}) (hp : tag R P r={p}) (ht : tag R P s={q})
      (hM : P \ targets R P Z={m})
      (hpS : ∃ y∈T, tag R P y={m,p})
      (hqS : (∃ y∈T, tag R P y={m,q}) ∨ ∃ d∈T, tag R P d={p,q}) :
      ∃ r s p q m : V, r≠s ∧ p≠q ∧ qSet R u C.z v={r,s} ∧
        tag R P r={p} ∧ tag R P s={q} ∧ P \ targets R P Z={m} ∧ (∃ y∈T,tag R P y={m,p}) ∧
        ((∃ y∈T, tag R P y={m,q}) ∨ ∃ d∈T, tag R P d={p,q}) :=
    ⟨r,s,p,q,m,h,hh,hq,hp,ht,hM,hpS,hqS⟩
  have bc : ∃ y∈T,tag R P y={b,c} := ⟨j,jT,tj⟩
  have ba : ∃ y∈T,tag R P y={b,a} := ⟨i,iT,ti.trans (Finset.pair_comm _ _)⟩
  have ab : ∃ y∈T,tag R P y={a,b} := ⟨i,iT,ti⟩
  have cb : ∃ y∈T,tag R P y={c,b} := ⟨j,jT,tj.trans (Finset.pair_comm _ _)⟩
  rcases order with ⟨hm',⟨hp,hq'⟩|⟨hp,hq'⟩⟩|⟨hm',⟨hp,hq'⟩|⟨hp,hq'⟩⟩|⟨hm',⟨hp,hq'⟩|⟨hp,hq'⟩⟩
  all_goals simp only [hm',hp,hq'] at hm tp tq npq
  · exact make b a c r s nrs npq hq tp tq hm ba (Or.inl bc)
  · exact make b a c s r nrs.symm npq.symm (hq.trans (Finset.pair_comm _ _)) tq tp hm ba (Or.inl bc)
  · exact make a b c r s nrs npq hq tp tq hm ab (Or.inr bc)
  · exact make a b c s r nrs.symm npq.symm (hq.trans (Finset.pair_comm _ _)) tq tp hm ab (Or.inr bc)
  · exact make c b a r s nrs npq hq tp tq hm cb (Or.inr ba)
  · exact make c b a s r nrs.symm npq.symm (hq.trans (Finset.pair_comm _ _)) tq tp hm cb (Or.inr ba)

#print axioms actual_p5_q2_shape_strong
end R39DoubleLedger


