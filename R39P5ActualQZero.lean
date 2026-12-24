module
public import R39P6QZeroReal
public import R39P5CapacityIn
@[expose] public section

namespace R39SelectedRoot
open R39StarTop R39P56Root R39P56Tags R39P56RootEntry R39P56Singleton
open R39LowClassification R39MuNames
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_p5_qzero_impossible (u v : V) (P : ActualP5Capacity R u v)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (hcap : ∀ x y, x≠y → ¬R x y → (Finset.univ.filter (fun z => R x z ∧ R y z)).card≤3)
    (h36 : Fintype.card V=36) (huv : R u v)
    (h37 : 37≤edgeCount R (resid R u P.z))
    (hq0 : (qSet R u P.z v).card=0) : False := by
  classical
  let S := (Finset.univ : Finset (Fin 6)).erase P.i |>.erase P.j
  have hk : P.j∈(Finset.univ : Finset (Fin 6)).erase P.i := by simp [P.ij.symm]
  have hs : S.card=4 := by
    have h1 := Finset.card_erase_add_one (Finset.mem_univ P.i)
    have h2 := Finset.card_erase_add_one hk
    rw [Finset.card_univ,Fintype.card_fin] at h1
    change S.card + 1 = _ at h2
    omega
  let o := S.orderIsoOfFin hs
  let row (i : Fin 4) : Fin 6 := (o i).val
  have rowIn (i : Fin 4) : row i∈S := (o i).property
  have rowj (i : Fin 4) : row i≠P.i := (Finset.mem_erase.mp (Finset.mem_erase.mp (rowIn i)).2).1
  have rowk (i : Fin 4) : row i≠P.j := (Finset.mem_erase.mp (rowIn i)).1
  have coverS (x : Fin 6) (xj : x≠P.i) (xk : x≠P.j) : ∃ i, row i=x := by
    have H : x∈S := by simp [S,xj,xk]
    exact ⟨o.symm ⟨x,H⟩,congrArg Subtype.val (o.apply_symm_apply ⟨x,H⟩)⟩
  let animal : Fin 4 ↪ V := ⟨fun i => P.E (some (row i),true),fun i j h => o.injective
    (Subtype.ext (Option.some.inj (congrArg Prod.fst (P.E.injective h))))⟩
  let p (i : Fin 4) := P.E (some (row i),false)
  let aSlot (i : Fin 3) : Slot := if i=0 then P.p else if i=1 then P.q else P.t
  have finAll : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 := by decide
  have asInj : Function.Injective aSlot := by
    intro i j hh
    obtain ⟨hp,hq,ht⟩|⟨hp,hq,ht⟩ := P.path_slots <;>
      rcases finAll i with rfl|rfl|rfl <;> rcases finAll j with rfl|rfl|rfl <;>
      simp [aSlot,hp,hq,ht,P.ij,P.ij.symm] at hh ⊢
  let a : Fin 3 ↪ V := ⟨fun i => P.E (aSlot i,false),fun i j h => asInj
    (congrArg Prod.fst (P.E.injective h))⟩
  have ns (s t : Slot) (h : s≠t) : P.E (s,false)≠P.E (t,false) :=
    fun H => h (congrArg Prod.fst (P.E.injective H))
  have pq : P.p≠P.q := by
    obtain ⟨hp,hq,_⟩|⟨hp,hq,_⟩ := P.path_slots <;> simp [hp,hq]
  have qt : P.q≠P.t := by
    obtain ⟨_,hq,ht⟩|⟨_,hq,ht⟩ := P.path_slots <;> simp [hq,ht,P.ij]
  refine actual_root_q0_no R u P.z v P.roots.1 P.roots.2.1 sym irr tri h36 h8 h9 huv
    P.roots.2.2.1 P.roots.2.2.2 hcap h37 animal p a ?_ ?_ ?_ ?_ ?_ (P.E (some P.i,true)) ?_ ?_
  · exact fun i => (P.T _).mpr ⟨row i,rfl⟩
  · exact fun i => P.singles _ (rowj i) (rowk i)
  · intro x hx hs
    obtain ⟨j,rfl⟩ := (P.T x).mp (qzero_forces_single_in_T R u P.z v hq0 x hx hs)
    have hj : j≠P.i := by
      intro H
      subst j
      change (tag R (side R u v) (P.E (some P.i,true))).card=1 at hs
      rw [P.double1,Finset.card_pair (ns _ _ pq)] at hs
      omega
    have hk' : j≠P.j := by
      intro H
      subst j
      change (tag R (side R u v) (P.E (some P.j,true))).card=1 at hs
      rw [P.double2,Finset.card_pair (ns _ _ qt)] at hs
      omega
    obtain ⟨i,hi⟩ := coverS j hj hk'
    exact ⟨i,congrArg (fun k : Fin 6 => P.E (some k,true)) hi⟩
  · intro i j h
    have HH : (some (row i) : Slot)=aSlot j := congrArg Prod.fst (P.E.injective h)
    obtain ⟨hp,hq,ht⟩|⟨hp,hq,ht⟩ := P.path_slots <;>
      rcases finAll j with rfl|rfl|rfl <;> simp [aSlot,hp,hq,ht,rowj,rowk] at HH
  · intro x hx
    obtain ⟨s,rfl⟩ := (P.left x).mp hx
    have coverA (s : Slot) (H : s=P.p ∨ s=P.q ∨ s=P.t) : ∃ i, a i=P.E (s,false) := by
      rcases H with rfl|rfl|rfl
      · exact ⟨0,by simp [a,aSlot] <;> rfl⟩
      · exact ⟨1,by simp [a,aSlot] <;> rfl⟩
      · exact ⟨2,by simp [a,aSlot] <;> rfl⟩
    cases s with
    | none =>
      right
      apply coverA
      obtain ⟨hp,hq,ht⟩|⟨hp,hq,ht⟩ := P.path_slots <;> simp [hp,hq,ht]
    | some j =>
      by_cases hj : j=P.i
      · subst j
        right
        apply coverA
        obtain ⟨hp,hq,ht⟩|⟨hp,hq,ht⟩ := P.path_slots <;> simp [hp,hq,ht]
      by_cases hk' : j=P.j
      · subst j
        right
        apply coverA
        obtain ⟨hp,hq,ht⟩|⟨hp,hq,ht⟩ := P.path_slots <;> simp [hp,hq,ht]
      obtain ⟨i,hi⟩ := coverS j hj hk'
      exact Or.inl ⟨i,congrArg (fun k : Fin 6 => P.E (some k,false)) hi⟩
  · exact (P.T _).mpr ⟨P.i,rfl⟩
  · have h0 : a 0 = P.E (P.p,false) := by rfl
    have h1 : a 1 = P.E (P.q,false) := by rfl
    rw [h0,h1]
    with_unfolding_all exact P.double1

#print axioms actual_p5_qzero_impossible
end R39SelectedRoot
