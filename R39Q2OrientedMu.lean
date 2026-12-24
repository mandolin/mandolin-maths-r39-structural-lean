module
public import R39Q2ActualW4
@[expose] public section

open scoped BigOperators
namespace R39DoubleLedger
open R39P56Tags R39P56Support R39P56Root R39SelectedRoot R39StarTop
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_p6_mu_reverse_orientation (u v : V) (C : ActualP6Capacity R u v) (huv : R u v) :
    q2Mu R v u=8 := by
  classical
  let P := left R u v
  let T := block R u C.z v
  let S := C.setup
  have hEq : (Finset.univ.filter (R v)).erase u=insert C.z T := by
    ext x
    simp only [T,block,resid,Finset.mem_erase,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    constructor
    · rintro ⟨hxu,hvx⟩
      by_cases h : x=C.z
      · exact Or.inl h
      · refine Or.inr ⟨⟨hxu,h,?_,?_⟩,hvx⟩
        · intro hux
          exact S.tri u v x huv hvx ((S.sym _ _).mp hux)
        · intro hzx
          exact S.tri C.z v x C.roots.2.2.1 hvx ((S.sym _ _).mp hzx)
    · rintro (rfl|⟨⟨ne,_,_,_⟩,hx⟩)
      · exact ⟨C.roots.1.symm,(S.sym _ _).mp C.roots.2.2.1⟩
      · exact ⟨ne,hx⟩
  have tz : C.z∉T := fun h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.2.1 rfl
  have noZ : tag R P C.z=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hp,hz⟩ := Finset.mem_filter.mp hx
    have hh : x∈(Finset.univ.filter (R u)).erase v := hp
    obtain ⟨hne,hu⟩ := Finset.mem_erase.mp hh
    exact hne (C.roots.2.2.2 x (Finset.mem_filter.mp hu).2 hz)
  have eqSum : q2Mu R v u=∑ x∈T,(tag R P x).card := by
    unfold q2Mu
    change (((((Finset.univ.filter (R v)).erase u) ×ˢ P).filter (fun k => R k.1 k.2))).card=_
    rw [hEq,Finset.card_filter,Finset.sum_product,Finset.sum_insert tz]
    simp_rw [←Finset.card_filter]
    change (tag R P C.z).card+(∑ x∈T,(tag R P x).card)=_
    simp [noZ]
  let emb : Fin 6 ↪ V := ⟨fun i => C.E (some i,true),fun _ _ h => Option.some.inj
    (congrArg (fun a : R39MuNames.Vert => a.1) (C.E.injective h))⟩
  have tEq : T=(Finset.univ : Finset (Fin 6)).map emb := by
    ext x
    rw [C.T x]
    simp [emb] <;> rfl
  have hne (i j : Fin 6) (h : i≠j) : C.E (some i,false)≠C.E (some j,false) := by
    intro H
    exact h (Option.some.inj (congrArg (fun a : R39MuNames.Vert => a.1) (C.E.injective H)))
  have tags (i : Fin 6) :
      (tag R P (emb i)).card=1+(if i=C.j then 1 else 0)+(if i=C.k then 1 else 0) := by
    change (tag R (side R u v) (C.E (some i,true))).card=_
    by_cases ij : i=C.j
    · subst i
      rw [C.double1,Finset.card_pair (hne _ _ C.ids.1)]
      simp [C.ids.2.2]
    by_cases ik : i=C.k
    · subst i
      rw [C.double2,Finset.card_pair (hne _ _ C.ids.2.2)]
      simp [C.ids.2.2.symm]
    · rw [C.singles i ij ik,Finset.card_singleton]
      simp [ij,ik]
  rw [eqSum,tEq,Finset.sum_map]
  simp_rw [tags,Finset.sum_add_distrib,Fintype.sum_ite_eq']
  simp

#print axioms actual_p6_mu_reverse_orientation
end R39DoubleLedger

