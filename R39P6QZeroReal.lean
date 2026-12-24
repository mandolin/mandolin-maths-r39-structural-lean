module
public import R39P6CapacityIn
public import R39P56Singleton
public import R39PinnedFinsetSort
@[expose] public section


namespace R39SelectedRoot
open R39StarTop R39P56Root R39P56Tags R39P56RootEntry R39P56Singleton
open R39LowClassification R39MuNames
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem qzero_forces_single_in_T (u z v : V)
    (hq0 : (qSet R u z v).card=0) (x : V) (hx : x∈resid R u z)
    (hs : (tag R (left R u v) x).card=1) :
    x∈block R u z v := by
  apply Finset.mem_filter.mpr
  refine ⟨hx,?_⟩
  by_contra hn
  have H : x∈qSet R u z v := Finset.mem_filter.mpr ⟨hx,hn,hs⟩
  have hpos := Finset.card_pos.mpr ⟨x,H⟩
  omega

theorem actual_p6_qzero_impossible (u v : V) (P : ActualP6Capacity R u v)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (hcap : ∀ x y, x≠y → ¬R x y → (Finset.univ.filter (fun z => R x z ∧ R y z)).card≤3)
    (h36 : Fintype.card V=36) (huv : R u v)
    (h37 : 37≤edgeCount R (resid R u P.z))
    (hq0 : (qSet R u P.z v).card=0) : False := by
  classical
  let S := (Finset.univ : Finset (Fin 6)).erase P.j |>.erase P.k
  have hk : P.k∈(Finset.univ : Finset (Fin 6)).erase P.j := by simp [P.ids.2.2.symm]
  have hs : S.card=4 := by
    have h1 := Finset.card_erase_add_one (Finset.mem_univ P.j)
    have h2 := Finset.card_erase_add_one hk
    rw [Finset.card_univ,Fintype.card_fin] at h1
    change S.card + 1 = _ at h2
    omega
  let o := S.orderIsoOfFin hs
  let row (i : Fin 4) : Fin 6 := (o i).val
  have rowIn (i : Fin 4) : row i∈S := (o i).property
  have rowj (i : Fin 4) : row i≠P.j := (Finset.mem_erase.mp (Finset.mem_erase.mp (rowIn i)).2).1
  have rowk (i : Fin 4) : row i≠P.k := (Finset.mem_erase.mp (rowIn i)).1
  have coverS (x : Fin 6) (xj : x≠P.j) (xk : x≠P.k) : ∃ i, row i=x := by
    have H : x∈S := by simp [S,xj,xk]
    exact ⟨o.symm ⟨x,H⟩,congrArg Subtype.val (o.apply_symm_apply ⟨x,H⟩)⟩
  let animal : Fin 4 ↪ V := ⟨fun i => P.E (some (row i),true),fun i j h => o.injective
    (Subtype.ext (Option.some.inj (congrArg Prod.fst (P.E.injective h))))⟩
  let p (i : Fin 4) := P.E (some (row i),false)
  let aSlot (i : Fin 3) : Slot := if i=0 then some P.j else if i=1 then some P.k else none
  have finAll : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 := by decide
  have asInj : Function.Injective aSlot := by
    intro i j hh
    rcases finAll i with rfl|rfl|rfl <;> rcases finAll j with rfl|rfl|rfl <;>
      simp [aSlot,P.ids.2.2,P.ids.2.2.symm] at hh ⊢
  let a : Fin 3 ↪ V := ⟨fun i => P.E (aSlot i,false),fun i j h => asInj
    (congrArg Prod.fst (P.E.injective h))⟩
  refine actual_root_q0_no R u P.z v P.roots.1 P.roots.2.1 sym irr tri h36 h8 h9 huv
    P.roots.2.2.1 P.roots.2.2.2 hcap h37 animal p a ?_ ?_ ?_ ?_ ?_ (P.E (some P.k,true)) ?_ ?_
  · exact fun i => (P.T _).mpr ⟨row i,rfl⟩
  · exact fun i => P.singles _ (rowj i) (rowk i)
  · intro x hx hs
    obtain ⟨j,rfl⟩ := (P.T x).mp (qzero_forces_single_in_T R u P.z v hq0 x hx hs)
    have hj : j≠P.j := by
      intro H
      subst j
      have eq := P.double1
      change (tag R (side R u v) (P.E (some P.j,true))).card=1 at hs
      rw [eq,Finset.card_pair] at hs
      · omega
      · exact fun hh => P.ids.1 (Option.some.inj (congrArg Prod.fst (P.E.injective hh)))
    have hk' : j≠P.k := by
      intro H
      subst j
      have eq := P.double2
      change (tag R (side R u v) (P.E (some P.k,true))).card=1 at hs
      rw [eq,Finset.card_pair] at hs
      · omega
      · exact fun hh => P.ids.2.2 (Option.some.inj (congrArg Prod.fst (P.E.injective hh)))
    obtain ⟨i,hi⟩ := coverS j hj hk'
    exact ⟨i,congrArg (fun k : Fin 6 => P.E (some k,true)) hi⟩
  · intro i j h
    have HH : (some (row i) : Slot)=aSlot j := congrArg Prod.fst (P.E.injective h)
    rcases finAll j with rfl|rfl|rfl <;> simp [aSlot,rowj,rowk] at HH
  · intro x hx
    obtain ⟨s,rfl⟩ := (P.left x).mp hx
    cases s with
    | none => exact Or.inr ⟨2,rfl⟩
    | some j =>
      by_cases hj : j=P.j
      · subst j
        exact Or.inr ⟨0,rfl⟩
      by_cases hk' : j=P.k
      · subst j
        exact Or.inr ⟨1,rfl⟩
      obtain ⟨i,hi⟩ := coverS j hj hk'
      exact Or.inl ⟨i,congrArg (fun k : Fin 6 => P.E (some k,false)) hi⟩
  · exact (P.T _).mpr ⟨P.k,rfl⟩
  · exact P.double2

#print axioms actual_p6_qzero_impossible
end R39SelectedRoot
