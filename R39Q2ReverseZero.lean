module
public import R39Q2TwoRows
@[expose] public section

namespace R39DoubleLedger
open R39P56Tags R39P56Support R39P56Root R39P56Singleton R39SelectedRoot
open R39LayerThree R39StarTop R39RootActual R39CrossActual R39RootBudget R39Skeleton
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_p6_q2_reverse_zero (u v : V) (C : ActualP6Capacity R u v)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (hcap : ∀ a b, a≠b → ¬R a b → (Finset.univ.filter (fun x => R a x ∧ R b x)).card≤3)
    (h36 : Fintype.card V=36) (huv : R u v)
    (hr : ∀ q : RootBlack R u, actualLabel R u q=1 ∨ actualLabel R u q=2 ∨ actualLabel R u q=3)
    (rows : ∀ x, layerEdges (inside R u) (actualLabel R u) 1 x+actualLabel R u x ≤
      layerEdges (inside R u) (actualLabel R u) 3 x+2)
    (low : layerCard (actualLabel R u) 1≤3)
    (hq : (qSet R u C.z v).card=2)
    (hrRev : ∀ q : RootBlack R C.z, actualLabel R C.z q=1 ∨ actualLabel R C.z q=2 ∨ actualLabel R C.z q=3)
    (rowsRev : ∀ x, layerEdges (inside R C.z) (actualLabel R C.z) 1 x+actualLabel R C.z x ≤
      layerEdges (inside R C.z) (actualLabel R C.z) 3 x+2) :
    (qSet R C.z u v).card=0 ∧ layerCard (actualLabel R C.z) 1=3 := by
  classical
  let z := C.z
  let U : RootBlack R z := ⟨u,C.roots.1,fun H => C.roots.2.1 H⟩
  let L := actualLabel R z
  let E := inside R z
  have hzu : ¬R z u := fun H => C.roots.2.1 ((sym _ _).mp H)
  have reg (x : V) : (Finset.univ.filter (fun y : V => R y x)).card=8 := by
    have H : Finset.univ.filter (fun y : V => R y x)=Finset.univ.filter (R x) := by
      ext y; simp only [Finset.mem_filter,Finset.mem_univ,true_and]; exact sym _ _
    rw [H]; exact h8 x
  have one : L U=1 := by
    have H : (rootRed R z).filter (fun x => R x U.val)={v} := by
      ext x
      simp only [rootRed,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact ⟨fun h => C.roots.2.2.2 x ((sym _ _).mp h.2) h.1,
        fun h => h.symm ▸ ⟨C.roots.2.2.1,(sym _ _).mp huv⟩⟩
    change ((rootRed R z).filter (fun x => R x U.val)).card=1
    rw [H,Finset.card_singleton]
  obtain ⟨_,m38,_,_,_⟩ := actual_p6_q2_ten_doubles R u v C sym irr tri h9 h8 hcap h36 huv hr low hq
  have swap : resid R z u=resid R u z := by
    ext x
    simp only [resid,Finset.mem_filter,Finset.mem_univ,true_and]
    tauto
  have mRev : R39P56RootEntry.edgeCount R (resid R z u)=38 := swap.symm ▸ m38
  have mar := (actual_margin_z R z U sym irr tri h36 reg hrRev one).2
  change (R39P56RootEntry.edgeCount R (resid R z u):ℤ)=37+eps E L U at mar
  rw [mRev] at mar
  have ep : eps E L U=1 := by omega
  have h27 := actual_root_black_card R z h36 (irr _) (reg z)
  have h56 := actual_root_label_total R z sym irr tri reg
  have deg := actual_degree_add_label R z sym reg
  have sy (a b : RootBlack R z) : E a b ↔ E b a := sym _ _
  have low4 := R39RootBudget.actual_root_singletons_le_four E L sy hrRev h27 h56 deg rowsRev
  have h3 : layerCard L 1≤3 := by
    by_contra hn
    have h4 : layerCard L 1=4 := by omega
    have sat := (R39RootBudget.actual_root_saturation E L sy hrRev h27 h56 deg rowsRev h4).2.2 U
    unfold eps at ep
    omega
  obtain ⟨ct,ck⟩ := actual_p6_q2_two_rows R u v C sym irr tri h9 h8 hcap h36 huv hr rows low hq
  let t := C.E (none,false)
  let k := C.E (some C.k,false)
  have tk : t≠k := fun h => by
    have e := congrArg (fun a : R39MuNames.Vert => a.1) (C.E.injective h)
    simp [t,k] at e
  have r2 : 2≤((left R u v).filter (fun x => ((resid R u z).filter (R x)).card=6)).card := by
    have sub : ({t,k}:Finset V) ⊆ (left R u v).filter (fun x => ((resid R u z).filter (R x)).card=6) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with h|h
      · subst x
        exact Finset.mem_filter.mpr ⟨(C.left _).mpr ⟨none,rfl⟩,ct⟩
      · obtain rfl := Finset.mem_singleton.mp h
        exact Finset.mem_filter.mpr ⟨(C.left _).mpr ⟨some C.k,rfl⟩,ck⟩
    simpa [Finset.card_pair tk] using Finset.card_le_card sub
  have B := actual_reverse_six_rows_force_no_U_single R u z v C.roots.1.symm hzu sym irr tri h8 huv
    C.roots.2.2.1 C.roots.2.2.2
    (actual_P56_tag_positive R (actual_single_root_setup R z u v sym irr tri h9 h8 hzu C.roots.2.2.1 huv
      (fun x h1 h2 => C.roots.2.2.2 x h2 h1)))
    (by rwa [standalone_single_layer R z sym]) r2
  exact ⟨B.1,(standalone_single_layer R z sym).symm.trans B.2.1⟩

#print axioms actual_p6_q2_reverse_zero
end R39DoubleLedger


