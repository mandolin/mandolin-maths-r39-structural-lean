module
public import R39EightTwoExtras
public import R39MuBridge
@[expose] public section


namespace R39EightTrue
open R39LowClassification R39EightTwoExtras
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

/-- Actual cross-row bound from the same graph: the opposite root is black
to the row point, and the row already shares the other root with it. -/
theorem opposing_root_row_cap (u v x : V) (B : Fin 7 ↪ V)
    (sym : ∀ a b, R a b ↔ R b a)
    (hvu : R v u) (hxu : R x u) (hxv : x≠v) (hblack : ¬R v x)
    (hB : ∀ j, R v (B j)) (hn : ∀ j, B j≠u)
    (hcap : ∀ a b, a≠b → ¬R a b →
      (Finset.univ.filter (fun z => R a z ∧ R b z)).card≤3) :
    (Finset.univ.filter (fun j => R x (B j))).card≤2 := by
  classical
  let D := (Finset.univ.filter (fun j => R x (B j))).map B
  have hu : u∉D := by
    intro h
    obtain ⟨j,_,he⟩ := Finset.mem_map.mp h
    exact hn j he
  have hs : insert u D ⊆ Finset.univ.filter (fun z => R v z ∧ R x z) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvu,hxu⟩
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hB j,(Finset.mem_filter.mp hj).2⟩
  have H := (Finset.card_le_card hs).trans (hcap v x hxv.symm hblack)
  rw [Finset.card_insert_of_notMem hu] at H
  simpa [D] using (show D.card≤2 by omega)

theorem indexed_row_cap (u v : V) (f g : Slot ↪ V)
    (sym : ∀ a b, R a b ↔ R b a) (hvu : R v u) (huv : R u v)
    (hru : ∀ i, R (f i) u) (hrv : ∀ i, R (g i) v)
    (hfu : ∀ i, f i≠v) (hgv : ∀ i, g i≠u)
    (hblackF : ∀ i, ¬R v (f i)) (hblackG : ∀ i, ¬R u (g i))
    (hcap : ∀ a b, a≠b → ¬R a b →
      (Finset.univ.filter (fun z => R a z ∧ R b z)).card≤3) :
    let C := Finset.univ.filter (fun k : Slot × Slot => R (f k.1) (g k.2))
    (∀ i : Slot, (C.filter (fun p => p.1=i)).card≤2) ∧
    (∀ j : Slot, (C.filter (fun p => p.2=j)).card≤2) := by
  classical
  dsimp
  constructor
  · intro i
    let B := R39MuNames.slot7.toEmbedding.trans g
    have h := opposing_root_row_cap R u v (f i) B sym hvu (hru i) (hfu i) (hblackF i)
      (fun j => (sym _ _).mp (hrv _)) (fun j => hgv _) hcap
    let M : Fin 7 ↪ Slot × Slot := ⟨fun j => (i,R39MuNames.slot7 j),
      fun _ _ h => R39MuNames.slot7.injective (congrArg Prod.snd h)⟩
    have hset :
        (Finset.univ.filter (fun j => R (f i) (B j))).map M =
        (Finset.univ.filter (fun k : Slot × Slot => R (f k.1) (g k.2))).filter
          (fun p => p.1=i) := by
      ext ⟨a,b⟩
      constructor
      · intro hx
        obtain ⟨j,hj,he⟩ := Finset.mem_map.mp hx
        have ha : i=a := congrArg Prod.fst he
        have hb : R39MuNames.slot7 j=b := congrArg Prod.snd he
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ha ▸ hb ▸ (Finset.mem_filter.mp hj).2⟩,ha.symm⟩
      · intro h
        obtain ⟨hh,ha⟩ := Finset.mem_filter.mp h
        change a=i at ha
        subst a
        obtain ⟨j,hj⟩ := R39MuNames.slot7.surjective b
        refine Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,Prod.ext rfl hj⟩
        change R (f i) (g (R39MuNames.slot7 j))
        rw [hj]
        exact (Finset.mem_filter.mp hh).2
    rw [← hset,Finset.card_map]
    exact h
  · intro j
    let A := R39MuNames.slot7.toEmbedding.trans f
    have h := opposing_root_row_cap R v u (g j) A sym huv (hrv j) (hgv j) (hblackG j)
      (fun i => (sym _ _).mp (hru _)) (fun i => hfu _) hcap
    let M : Fin 7 ↪ Slot × Slot := ⟨fun i => (R39MuNames.slot7 i,j),
      fun _ _ h => R39MuNames.slot7.injective (congrArg Prod.fst h)⟩
    have hset :
        (Finset.univ.filter (fun i => R (g j) (A i))).map M =
        (Finset.univ.filter (fun k : Slot × Slot => R (f k.1) (g k.2))).filter
          (fun p => p.2=j) := by
      ext ⟨a,b⟩
      constructor
      · intro hx
        obtain ⟨i,hi,he⟩ := Finset.mem_map.mp hx
        have ha : R39MuNames.slot7 i=a := congrArg Prod.fst he
        have hb : j=b := congrArg Prod.snd he
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ha ▸ hb ▸ (sym _ _).mp (Finset.mem_filter.mp hi).2⟩,hb.symm⟩
      · intro h
        obtain ⟨hh,hb⟩ := Finset.mem_filter.mp h
        change b=j at hb
        subst b
        obtain ⟨i,hi⟩ := R39MuNames.slot7.surjective a
        refine Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,Prod.ext hi rfl⟩
        change R (g j) (f (R39MuNames.slot7 i))
        rw [hi]
        exact (sym _ _).mp (Finset.mem_filter.mp hh).2
    rw [←hset,Finset.card_map]
    exact h

#print axioms opposing_root_row_cap
#print axioms indexed_row_cap
end R39EightTrue
