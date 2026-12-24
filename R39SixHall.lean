module
public import R39MatchingActual
public import R39PinnedHallFinite
@[expose] public section

namespace R39SixHall
variable {V : Type*} [DecidableEq V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_hall_deficiency_le_one
    (A B : Fin 7 ↪ V)
    (hd : ∀ i j, A i≠B j)
    (hA : ∀ i j, ¬R (A i) (A j)) (hB : ∀ i j, ¬R (B i) (B j))
    (sym : ∀ x y, R x y ↔ R y x)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (S : Finset (Fin 7)) :
    S.card ≤ (Finset.univ.filter (fun j => ∃ i∈S, R (A i) (B j))).card + 1 := by
  classical
  let N := Finset.univ.filter (fun j => ∃ i∈S, R (A i) (B j))
  let U := Finset.univ.filter (fun j => ¬∃ i∈S, R (A i) (B j))
  let Q := S.map A ∪ U.map B
  have hu : N.card+U.card=7 := by
    simpa [N,U] using
      (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin 7))) (fun j => ∃ i∈S, R (A i) (B j)))
  have hdisj : Disjoint (S.map A) (U.map B) := by
    apply Finset.disjoint_left.mpr
    intro x ha hb
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hb
    exact hd i j hj.symm
  have hq : Q.card=S.card+U.card := by simp [Q,Finset.card_union_of_disjoint hdisj]
  change S.card≤N.card+1
  by_contra! h
  have hc : Fintype.card (Fin 9) ≤ Fintype.card {x : V // x∈Q} := by
    rw [Fintype.card_fin,Fintype.card_coe,hq]
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hc
  obtain ⟨i,j,_,hr⟩ := h9 (g.trans ⟨Subtype.val,Subtype.val_injective⟩)
  have hQ (x y : V) (hx : x∈Q) (hy : y∈Q) : ¬R x y := by
    rcases Finset.mem_union.mp hx with hx|hx <;>
      rcases Finset.mem_union.mp hy with hy|hy
    all_goals obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hx
    all_goals obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp hy
    · exact hA _ _
    · exact fun r => (Finset.mem_filter.mp hl).2 ⟨_,hk,r⟩
    · exact fun r => (Finset.mem_filter.mp hk).2 ⟨_,hl,(sym _ _).mp r⟩
    · exact hB _ _
  exact hQ _ _ (g i).property (g j).property hr

#print axioms actual_hall_deficiency_le_one
end R39SixHall
namespace R39SixHall
variable {V : Type*} [DecidableEq V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_exists_six_matching
    (A B : Fin 7 ↪ V)
    (hd : ∀ i j, A i≠B j)
    (hA : ∀ i j, ¬R (A i) (A j)) (hB : ∀ i j, ¬R (B i) (B j))
    (sym : ∀ x y, R x y ↔ R y x)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j)) :
    ∃ L K : Fin 6 ↪ Fin 7, ∀ i, R (A (L i)) (B (K i)) := by
  classical
  let O : Fin 7 ↪ Option (Fin 7) := ⟨some,fun _ _ h => Option.some.inj h⟩
  let N (i : Fin 7) := Finset.univ.filter (fun j => R (A i) (B j))
  let t (i : Fin 7) := insert none ((N i).map O)
  have Hall (S : Finset (Fin 7)) : S.card ≤ (S.biUnion t).card := by
    by_cases hS : S.Nonempty
    · obtain ⟨i0,hi0⟩ := hS
      let Q := Finset.univ.filter (fun j => ∃ i∈S, R (A i) (B j))
      have hs : insert none (Q.map O) ⊆ S.biUnion t := by
        intro z hz
        obtain rfl|h := Finset.mem_insert.mp hz
        · exact Finset.mem_biUnion.mpr ⟨i0,hi0,Finset.mem_insert_self _ _⟩
        · obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp h
          obtain ⟨i,hi,hH⟩ := (Finset.mem_filter.mp hj).2
          exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_insert_of_mem
            (Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hH⟩,rfl⟩)⟩
      have hn : none∉Q.map O := by
        intro H
        obtain ⟨j,_,hh⟩ := Finset.mem_map.mp H
        change some j = none at hh
        cases hh
      have h := Finset.card_le_card hs
      rw [Finset.card_insert_of_notMem hn,Finset.card_map] at h
      exact (actual_hall_deficiency_le_one R A B hd hA hB sym h9 S).trans h
    · simp [Finset.not_nonempty_iff_eq_empty.mp hS]
  obtain ⟨f,hf,hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp Hall
  let Good := Finset.univ.filter (fun i => f i≠none)
  let Bad := Finset.univ.filter (fun i => f i=none)
  have hGB : Bad.card+Good.card=7 := by
    simpa [Good,Bad] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 7))) (fun i => f i=none)
  have hbad : Bad.card≤1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact hf ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  have hgood : Fintype.card (Fin 6) ≤ Fintype.card {i : Fin 7 // i∈Good} := by
    rw [Fintype.card_fin,Fintype.card_coe]
    omega
  obtain ⟨l⟩ := Function.Embedding.nonempty_of_card_le hgood
  let L := l.trans (⟨Subtype.val,Subtype.val_injective⟩ :
    {i : Fin 7 // i∈Good} ↪ Fin 7)
  have cert (i : Fin 6) : ∃ j, f (L i)=some j ∧ R (A (L i)) (B j) := by
    have hnone : f (L i)≠none := (Finset.mem_filter.mp (l i).property).2
    have ht := (Finset.mem_insert.mp (hmem (L i))).resolve_left hnone
    obtain ⟨j,hj,hEq⟩ := Finset.mem_map.mp ht
    exact ⟨j,hEq.symm,(Finset.mem_filter.mp hj).2⟩
  choose k hfk hR using cert
  let K : Fin 6 ↪ Fin 7 := ⟨k, by
    intro i j he
    exact L.injective (hf ((hfk i).trans ((congrArg some he).trans (hfk j).symm)))⟩
  exact ⟨L,K,hR⟩

#print axioms actual_exists_six_matching
end R39SixHall
