module
public import R39P6QZeroReal
@[expose] public section


namespace R39SelectedRoot
open R39P56Root R39P56RootEntry R39P56Support R39P56Singleton R39P56Tags
open R39RootBudget R39RootActual R39CrossActual R39Skeleton R39StarTop
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem standalone_single_layer (u : V) (sym : ∀ a b, R a b ↔ R b a) :
    (singleLayer R u).card=layerCard (actualLabel R u) 1 := by
  let S : Finset (RootBlack R u) := Finset.univ.filter (fun x => actualLabel R u x=1)
  let val : RootBlack R u ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have lab (x : RootBlack R u) : label R u x.val=actualLabel R u x := by
    apply congrArg Finset.card
    ext y
    simp only [label,actualLabel,rootRed,Finset.mem_filter,Finset.mem_univ,true_and,sym x.val y]
  have hE : S.map val=singleLayer R u := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,y.property.1,fun H => y.property.2 ((sym _ _).mp H),
        (lab y).trans ((Finset.mem_filter.mp hy).2)⟩
    · intro hx
      obtain ⟨_,hu,hr,hl⟩ := Finset.mem_filter.mp hx
      have hrev : ¬R x u := fun H => hr ((sym _ _).mp H)
      refine Finset.mem_map.mpr ⟨⟨x,hu,hrev⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
      exact (lab ⟨x,hu,hrev⟩).symm.trans hl
  rw [←hE,Finset.card_map]
  rfl

theorem actual_P56_tag_positive {S Z : Finset V} {z : V}
    (H : Setup R S Z z) (x : V) (hx : x∈Z) :
    1≤(tag R S x).card := by
  by_contra hh
  have he : tag R S x=∅ := Finset.card_eq_zero.mp (by omega)
  apply H.irr x
  refine actual_forces_deficit_edge R H {x} ∅ x x (by simpa using hx) (by simp [he]) (by simp) ?_
  intro a ha b hb _
  exact Or.inl ⟨Finset.mem_singleton.mp ha,Finset.mem_singleton.mp hb⟩

theorem actual_p6_q_one_or_two (u v : V) (P : ActualP6Capacity R u v)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (hcap : ∀ x y, x≠y → ¬R x y → (Finset.univ.filter (fun z => R x z ∧ R y z)).card≤3)
    (h36 : Fintype.card V=36) (huv : R u v)
    (h37 : 37≤edgeCount R (resid R u P.z))
    (low : layerCard (actualLabel R u) 1≤3) :
    (qSet R u P.z v).card=1 ∨ (qSet R u P.z v).card=2 := by
  have H := actual_q_eq_layer R u P.z v P.roots.1 P.roots.2.1 sym irr huv
    P.roots.2.2.1 P.roots.2.2.2 (actual_P56_tag_positive R P.setup)
  rw [standalone_single_layer R u sym] at H
  have not0 := actual_p6_qzero_impossible R u v P sym irr tri h9 h8 hcap h36 huv h37
  by_contra! hn
  apply not0
  omega

#print axioms actual_p6_q_one_or_two

theorem real_singleton_tag_injective {A Z : Finset V} {z : V}
    (H : Setup R A Z z) (x y p : V) (hx : x∈Z) (hy : y∈Z)
    (tx : tag R A x={p}) (ty : tag R A y={p}) : x=y := by
  by_contra hne
  have red := actual_forces_deficit_edge R H {x,y} {p} x y
    (by intro a ha; rcases Finset.mem_insert.mp ha with rfl|h; exact hx; rw [Finset.mem_singleton.mp h]; exact hy)
    (by intro a ha; rcases Finset.mem_insert.mp ha with rfl|ha
        · rw [tx]
        · rw [Finset.mem_singleton.mp ha,ty])
    (by simp [hne]) (by
      intro a ha b hb hr
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      · exact (H.irr _ hr).elim
      · exact Or.inl ⟨rfl,rfl⟩
      · exact Or.inr ⟨rfl,rfl⟩
      · exact (H.irr _ hr).elim)
  have hblack := shared_tag_black R A x y p H.sym H.tri
    (by simp [tx]) (by simp [ty])
  exact hblack red

theorem actual_p6_q_targets (u v : V) (P : ActualP6Capacity R u v)
    {x : V} (hx : x∈qSet R u P.z v) :
    tag R (left R u v) x={P.E (some P.j,false)} ∨
    tag R (left R u v) x={P.E (some P.k,false)} ∨
    tag R (left R u v) x={P.E (none,false)} := by
  obtain ⟨hZ,hN,hL⟩ := Finset.mem_filter.mp hx
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hL
  have hpA : p∈side R u v := (Finset.mem_filter.mp (hp.symm ▸ Finset.mem_singleton_self p)).1
  obtain ⟨s,rfl⟩ := (P.left p).mp hpA
  cases s with
  | none => exact Or.inr (Or.inr hp)
  | some i =>
    by_cases h1 : i=P.j
    · subst i; exact Or.inl hp
    by_cases h2 : i=P.k
    · subst i; exact Or.inr (Or.inl hp)
    have T := (P.T _).mpr ⟨i,rfl⟩
    have eq := real_singleton_tag_injective R P.setup x (P.E (some i,true))
      (P.E (some i,false)) hZ (Finset.mem_filter.mp T).1 hp (P.singles i h1 h2)
    exact (hN (eq.symm ▸ (Finset.mem_filter.mp T).2)).elim

#print axioms actual_p6_q_targets

end R39SelectedRoot
