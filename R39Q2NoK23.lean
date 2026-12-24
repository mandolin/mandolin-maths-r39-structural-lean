module
public import R39P6Q2Wings
@[expose] public section


namespace R39DoubleLedger
open R39P56Tags R39P56Support R39P56Root R39P56Singleton R39SelectedRoot
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem card_four_of_tag_distinct (P : Finset V) (a b c d : V)
    (hab : tag R P a≠tag R P b) (hac : tag R P a≠tag R P c)
    (had : tag R P a≠tag R P d) (hbc : tag R P b≠tag R P c)
    (hbd : tag R P b≠tag R P d) (hcd : tag R P c≠tag R P d) :
    ({a,b,c,d} : Finset V).card=4 := by
  have ab : a≠b := fun e => hab (congrArg (tag R P) e)
  have ac : a≠c := fun e => hac (congrArg (tag R P) e)
  have ad : a≠d := fun e => had (congrArg (tag R P) e)
  have bc : b≠c := fun e => hbc (congrArg (tag R P) e)
  have bd : b≠d := fun e => hbd (congrArg (tag R P) e)
  have cd : c≠d := fun e => hcd (congrArg (tag R P) e)
  simp [Finset.card_insert_of_notMem,Finset.mem_insert,ab,ac,ad,bc,bd,cd]

theorem singleton_ne_pair (p q r : V) (h : q≠r) :
    ({p} : Finset V)≠{q,r} := by
  intro e
  have c := congrArg Finset.card e
  simp [Finset.card_pair h] at c

theorem fixed_pair_ne (p a b : V) (ha : a≠p) (hab : a≠b) :
    ({p,a} : Finset V)≠{p,b} := by
  intro e
  have H : a∈({p,b} : Finset V) := by rw [←e]; simp
  simpa [ha,hab] using H

theorem actual_q2Wings_inter_le_two (u z v r s p q : V)
    (S : Setup R (left R u v) (resid R u z) z)
    (hr : r∈qSet R u z v) (hs : s∈qSet R u z v)
    (tr : tag R (left R u v) r={p}) (ts : tag R (left R u v) s={q}) (hpq : p≠q) :
    (q2Wings R u z v p∩q2Wings R u z v q).card≤2 := by
  classical
  by_contra hn
  obtain ⟨X,hX,h3⟩ := Finset.exists_subset_card_eq (show 3≤(q2Wings R u z v p∩q2Wings R u z v q).card by omega)
  let I := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,h3] : Fintype.card {x // x∈X}=3)).symm
  let t (i : Fin 3) := (I i).val
  let P := left R u v
  change tag R P r={p} at tr
  change tag R P s={q} at ts
  let Z := resid R u z
  let a (i : Fin 3) := q2LeafTag R P (t i)
  have wr (i : Fin 3) : t i∈q2Wings R u z v p := (Finset.mem_inter.mp (hX (I i).property)).1
  have ws (i : Fin 3) : t i∈q2Wings R u z v q := (Finset.mem_inter.mp (hX (I i).property)).2
  have hl (i : Fin 3) := Finset.mem_filter.mp ((mem_q2Wings R u z v p _).mp (wr i)).1
  have tz (i : Fin 3) : t i∈Z := (Finset.mem_filter.mp (hl i).1).1
  have tt (i : Fin 3) : tag R P (t i)={a i} := q2LeafTag_eq R (hl i).2
  have hrz := (Finset.mem_filter.mp hr).1
  have hsz := (Finset.mem_filter.mp hs).1
  have neq (y b : V) (hy : y∈qSet R u z v) (ty : tag R P y={b}) (i : Fin 3) : b≠a i := by
    intro e
    have E := real_singleton_tag_injective R S y (t i) b (Finset.mem_filter.mp hy).1 (tz i) ty (by simpa [←e] using tt i)
    exact (Finset.mem_filter.mp hy).2.1 (E.symm ▸ (Finset.mem_filter.mp (hl i).1).2)
  have np := neq r p hr tr
  have nq := neq s q hs ts
  have na (i j : Fin 3) (h : i≠j) : a i≠a j := by
    intro e
    have E := real_singleton_tag_injective R S (t i) (t j) (a i) (tz i) (tz j) (tt i) (by simpa [←e] using tt j)
    exact h (I.injective (Subtype.ext E))
  have DR (i : Fin 3) : HasDouble R P Z p (a i) := ((mem_q2Wings R u z v p _).mp (wr i)).2
  have DS (i : Fin 3) : HasDouble R P Z q (a i) := ((mem_q2Wings R u z v q _).mp (ws i)).2
  choose dr hrd trd using DR
  choose ds hsd tsd using DS
  refine actual_no_k23_auxiliary R S r s p q t dr ds a hrz hsz tz hrd hsd ?_ ?_ ?_
    (fun i => actual_q2Wing_red R u z v r p _ S hr tr (wr i))
    (fun i => actual_q2Wing_red R u z v s q _ S hs ts (ws i)) tr ts tt trd tsd
  · intro i
    apply card_four_of_tag_distinct R P
    · simp only [tr,tsd]
      exact singleton_ne_pair _ _ _ (nq i)
    · simp [tr,ts,hpq]
    · simp only [tr,trd]
      exact singleton_ne_pair _ _ _ (np i)
    · simp only [ts,tsd]
      exact (singleton_ne_pair _ _ _ (nq i)).symm
    · simp only [tsd,trd]
      intro E
      have hx : q∈({p,a i}:Finset V) := by rw [←E]; simp
      exact (Finset.mem_insert.mp hx).elim hpq.symm (fun H => nq i (Finset.mem_singleton.mp H))
    · simp only [ts,trd]
      exact singleton_ne_pair _ _ _ (np i)
  · intro i j hij
    apply card_four_of_tag_distinct R P
    all_goals simp only [tt,trd]
    · simp [na i j hij]
    · exact singleton_ne_pair _ _ _ (np i)
    · exact singleton_ne_pair _ _ _ (np j)
    · exact singleton_ne_pair _ _ _ (np i)
    · exact singleton_ne_pair _ _ _ (np j)
    · exact fixed_pair_ne _ _ _ (np i).symm (na i j hij)
  · intro i j hij
    apply card_four_of_tag_distinct R P
    all_goals simp only [tt,tsd]
    · simp [na i j hij]
    · exact singleton_ne_pair _ _ _ (nq i)
    · exact singleton_ne_pair _ _ _ (nq j)
    · exact singleton_ne_pair _ _ _ (nq i)
    · exact singleton_ne_pair _ _ _ (nq j)
    · exact fixed_pair_ne _ _ _ (nq i).symm (na i j hij)

#print axioms actual_q2Wings_inter_le_two
end R39DoubleLedger


