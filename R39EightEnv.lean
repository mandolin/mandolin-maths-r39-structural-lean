module
public import R39EightDeg
@[expose] public section


namespace R39EightEnv
open R39MuNames R39LowClassification R39MatchingActual R39EightCapacities
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

noncomputable def outsideSet (u v : V) (E : Vert ↪ V) : Finset V :=
  Finset.univ.map (⟨Subtype.val,Subtype.val_injective⟩ : Outside u v (endpoint7 E) ↪ V)

theorem mem_outsideSet (u v : V) (E : Vert ↪ V) (x : V) :
    x∈outsideSet u v E ↔ x≠u ∧ x≠v ∧ ∀ k, x≠E k := by
  constructor
  · intro h
    obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp h
    exact ⟨w.property.1,w.property.2.1,(endpoint7_cover E w.val).mp w.property.2.2⟩
  · rintro ⟨hu,hv,hk⟩
    exact Finset.mem_map.mpr ⟨⟨x,hu,hv,(endpoint7_cover E x).mpr hk⟩,Finset.mem_univ _,rfl⟩

theorem exact_outer_card (u v : V) (E : Vert ↪ V)
    (C : Finset (Slot × Slot))
    (huv : u≠v) (heu : ∀ k, E k≠u) (hev : ∀ k, E k≠v)
    (hroot : ∀ k : Vert, (R (E k) u ↔ k.2=false) ∧ (R (E k) v ↔ k.2=true))
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (sym : ∀ a b, R a b ↔ R b a) (edge : ∀ a b, R (E a) (E b) ↔ Adj C a b)
    (k : Vert) :
    (extRed R (outsideSet u v E) (E k)).card + (Finset.univ.filter (Adj C k)).card=7 := by
  classical
  let e := endpoint7 E
  let f : Outside u v e ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have he : (Finset.univ.filter (fun w : Outside u v e => R w.val (E k))).map f =
      extRed R (outsideSet u v E) (E k) := by
    ext x
    constructor
    · intro hx
      obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨w,Finset.mem_univ _,rfl⟩,
        (Finset.mem_filter.mp hw).2⟩
    · intro hx
      obtain ⟨ho,hr⟩ := Finset.mem_filter.mp hx
      obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp ho
      exact Finset.mem_map.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩,rfl⟩
  have hd := R39EightDeg.outer_exact_from_named_degree R u v E C huv heu hev hroot h8 sym edge k
  rw [←he,Finset.card_map]
  exact hd

theorem outside_twenty (u v : V) (E : Vert ↪ V)
    (huv : u≠v) (heu : ∀ k, E k≠u) (hev : ∀ k, E k≠v)
    (h36 : Fintype.card V=36) :
    (outsideSet u v E).card=20 := by
  simp only [outsideSet,Finset.card_map,Finset.card_univ]
  exact R39MatchingActual.outside_twenty u v (endpoint7 E) huv (fun _ => heu _) (fun _ => hev _) h36

theorem same_side_overlap (u v : V) (E : Vert ↪ V)
    (sym : ∀ a b, R a b ↔ R b a)
    (hroot : ∀ k : Vert, (R (E k) u ↔ k.2=false) ∧ (R (E k) v ↔ k.2=true))
    (hcap : ∀ x y, x≠y → ¬R x y →
      (Finset.univ.filter (fun z => R x z ∧ R y z)).card≤3)
    (x y : Slot) (b : Bool) (hn : x≠y) (hblack : ¬R (E (x,b)) (E (y,b))) :
    (extRed R (outsideSet u v E) (E (x,b)) ∩ extRed R (outsideSet u v E) (E (y,b))).card≤2 := by
  have hne : E (x,b)≠E (y,b) := fun h => hn (congrArg Prod.fst (E.injective h))
  have hu : u∉outsideSet u v E := fun h => ((mem_outsideSet u v E _).mp h).1 rfl
  have hv : v∉outsideSet u v E := fun h => ((mem_outsideSet u v E _).mp h).2.1 rfl
  cases b
  · exact R39EightOverlap.shared_root_outside_overlap_two R _ u _ _ sym hu
      ((hroot _).1.mpr rfl) ((hroot _).1.mpr rfl) hne hblack hcap
  · exact R39EightOverlap.shared_root_outside_overlap_two R _ v _ _ sym hv
      ((hroot _).2.mpr rfl) ((hroot _).2.mpr rfl) hne hblack hcap

#print axioms exact_outer_card
#print axioms outside_twenty
#print axioms same_side_overlap
end R39EightEnv


