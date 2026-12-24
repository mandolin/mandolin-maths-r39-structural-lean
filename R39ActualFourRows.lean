module
public import R39P5ActualQOne
public import R39P5ActualQTwo
public import R39Q2ReverseP5
public import R39P6Q1Close
@[expose] public section

namespace R39DoubleLedger
open R39P56Tags R39P56Support R39P56Root R39P56Singleton R39SelectedRoot
open R39LayerThree R39StarTop R39RootActual R39CrossActual R39RootBudget R39Skeleton R39LowClassification
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_one_label_margin_bound (u z v : V) (huz : u≠z) (bn : ¬R u z)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8) (h36 : Fintype.card V=36)
    (huv : R u v) (hzv : R z v) (uniq : ∀ x, R u x → R z x → x=v)
    (hr : ∀ x : RootBlack R u, actualLabel R u x=1 ∨ actualLabel R u x=2 ∨ actualLabel R u x=3)
    (rows : ∀ x, layerEdges (inside R u) (actualLabel R u) 1 x+actualLabel R u x≤
      layerEdges (inside R u) (actualLabel R u) 3 x+2) :
    37≤R39P56RootEntry.edgeCount R (resid R u z) := by
  let b : RootBlack R u := ⟨z,huz.symm,fun h => bn ((sym _ _).mp h)⟩
  have one : actualLabel R u b=1 := by
    have H : (rootRed R u).filter (fun x => R x b.val)={v} := by
      ext x
      simp only [rootRed,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact ⟨fun h => uniq x h.1 ((sym _ _).mp h.2),fun e => e.symm ▸ ⟨huv,(sym _ _).mp hzv⟩⟩
    change ((rootRed R u).filter (fun x => R x b.val)).card=1
    rw [H,Finset.card_singleton]
  have reg (x : V) : (Finset.univ.filter (fun y : V => R y x)).card=8 := by
    simpa only [sym x] using h8 x
  have m := (actual_margin_z R u b sym irr tri h36 reg hr one).2
  have non : 0≤eps (inside R u) (actualLabel R u) b := by
    unfold eps
    have H := rows b
    omega
  change (R39P56RootEntry.edgeCount R (resid R u z):ℤ)=37+eps (inside R u) (actualLabel R u) b at m
  omega

theorem actual_no_p5_capacity (u v : V) (C : ActualP5Capacity R u v)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (hcap : ∀ a b, a≠b → ¬R a b → (Finset.univ.filter (fun x => R a x ∧ R b x)).card≤3)
    (h36 : Fintype.card V=36) (huv : R u v)
    (hr : ∀ x : RootBlack R u, actualLabel R u x=1 ∨ actualLabel R u x=2 ∨ actualLabel R u x=3)
    (rows : ∀ x, layerEdges (inside R u) (actualLabel R u) 1 x+actualLabel R u x≤
      layerEdges (inside R u) (actualLabel R u) 3 x+2) : False := by
  have h37 := actual_one_label_margin_bound R u C.z v C.roots.1 C.roots.2.1 sym irr tri h8 h36 huv C.roots.2.2.1
    C.roots.2.2.2 hr rows
  rcases actual_p5_q_cases R u v C sym irr tri h9 h8 hcap h36 huv hr rows h37 with ⟨hq,hd⟩|⟨hq,hd⟩
  · exact actual_p5_q1_impossible R u v C sym irr tri h8 huv hcap hd hq
  · exact actual_p5_q2_impossible R u v C sym irr tri h8 huv hcap hq hd

theorem actual_four_from_mother_rows (u : V)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a) (h9 : HasRedPair R 9)
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8) (h36 : Fintype.card V=36)
    (hcap : ∀ a b, a≠b → ¬R a b → (Finset.univ.filter (fun x => R a x ∧ R b x)).card≤3)
    (hr : ∀ u (x : RootBlack R u), actualLabel R u x=1 ∨ actualLabel R u x=2 ∨ actualLabel R u x=3)
    (rows : ∀ u x, layerEdges (inside R u) (actualLabel R u) 1 x+actualLabel R u x≤
      layerEdges (inside R u) (actualLabel R u) 3 x+2) :
    layerCard (actualLabel R u) 1=4 := by
  have no5 (a b : V) (hab : R a b) (k : ActualKind R a b .p5) : False := by
    rcases actual_p5_capacity_input R a b sym irr tri h9 h8 hab k with h|h
    · obtain ⟨C⟩ := h
      exact actual_no_p5_capacity R a b C sym irr tri h9 h8 hcap h36 hab (hr a) (rows a)
    · obtain ⟨C⟩ := h
      exact actual_no_p5_capacity R b a C sym irr tri h9 h8 hcap h36 ((sym _ _).mp hab) (hr b) (rows b)
  have no6 (v : RootRed R u) (low : layerCard (actualLabel R u) 1≤3)
      (k : ActualKind R u v.val .p6) : False := by
    have huv : R u v.val := v.property
    obtain ⟨C⟩ := actual_p6_capacity_input R u v.val sym irr tri h9 h8 huv k
    have h37 := actual_one_label_margin_bound R u C.z v.val C.roots.1 C.roots.2.1 sym irr tri h8 h36 huv
      C.roots.2.2.1 C.roots.2.2.2 (hr u) (rows u)
    rcases actual_p6_q_one_or_two R u v.val C sym irr tri h9 h8 hcap h36 huv h37 low with h|h
    · exact actual_p6_q1_impossible R u v.val C sym irr tri h9 h8 hcap h36 huv h37 (hr u) (rows u) low h
    · exact no5 C.z v.val C.roots.2.2.1
        (actual_p6_q2_forces_reverse_p5 R u v.val C sym irr tri h9 h8 hcap h36 huv (hr u) (rows u) low h (hr C.z) (rows C.z))
  exact actual_four_from_p56_exclusions R u h36 sym irr tri h9 h8 hcap (hr u)
    (fun a z => by rcases hr a z with h|h|h <;> omega) (rows u)
    (fun v => no5 u v.val v.property)
    (fun low v => no6 v low)

#print axioms actual_no_p5_capacity
#print axioms actual_four_from_mother_rows
end R39DoubleLedger

