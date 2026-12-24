module
public import R39EightReduce
public import R39EightLayout
public import R39ActualRange
@[expose] public section


namespace R39EightMaster
open R39MuNames R39LowClassification R39EightTwoExtras
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_eight_edge_only_three (u v : V)
    (h36 : Fintype.card V=36) (huv : R u v)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (hcap : ∀ x y, x≠y → ¬R x y →
      (Finset.univ.filter (fun z => R x z ∧ R y z)).card≤3)
    (hmu : (((((Finset.univ.filter (R u)).erase v) ×ˢ
      ((Finset.univ.filter (R v)).erase u)).filter (fun k => R k.1 k.2))).card=8) :
    ∃ E : Vert ↪ V,
      (∀ y, y∈(Finset.univ.filter (R u)).erase v ↔ ∃ i, E (i,false)=y) ∧
      (∀ y, y∈(Finset.univ.filter (R v)).erase u ↔ ∃ i, E (i,true)=y) ∧
      ∃ a b k, a≠b ∧ a∉matchingSix ∧ b∉matchingSix ∧
      TwoDescription a b k ∧ (k=.p4 ∨ k=.p5 ∨ k=.p6) ∧
      ∀ x y, R (E x) (E y) ↔ Adj (matchingSix∪{a,b}) x y := by
  classical
  let SA := (Finset.univ.filter (R u)).erase v
  let SB := (Finset.univ.filter (R v)).erase u
  have huv' : u≠v := fun e => irr u (e.symm ▸ huv)
  have hSA : SA.card=7 := by
    have hh := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ _,huv⟩)
    change SA.card+1 = _ at hh
    rw [h8] at hh
    omega
  have hSB : SB.card=7 := by
    have hh := Finset.card_erase_add_one
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(sym _ _).mp huv⟩)
    change SB.card+1 = _ at hh
    rw [h8] at hh
    omega
  let eA : Fin 7 ≃ {a : V // a∈SA} :=
    (finCongr (by simp [hSA])).trans (Fintype.equivFin _).symm
  let eB : Fin 7 ≃ {a : V // a∈SB} :=
    (finCongr (by simp [hSB])).trans (Fintype.equivFin _).symm
  let A : Fin 7 ↪ V := eA.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let B : Fin 7 ↪ V := eB.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have hAexact : Finset.univ.map A = SA := by
    ext x
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
      exact (eA i).property
    · intro hx
      obtain ⟨i,hi⟩ := eA.surjective ⟨x,hx⟩
      exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,congrArg Subtype.val hi⟩
  have hBexact : Finset.univ.map B = SB := by
    ext x
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
      exact (eB i).property
    · intro hx
      obtain ⟨i,hi⟩ := eB.surjective ⟨x,hx⟩
      exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,congrArg Subtype.val hi⟩
  have hAu (x) (hx : x∈SA) : R u x := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
  have hAv (x) (hx : x∈SA) : x≠v := (Finset.mem_erase.mp hx).1
  have hBv (x) (hx : x∈SB) : R v x := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
  have hBu (x) (hx : x∈SB) : x≠u := (Finset.mem_erase.mp hx).1
  have hDisj (x y) (hx : x∈SA) (hy : y∈SB) : x≠y := by
    rintro rfl
    exact tri _ _ _ huv (hBv _ hy) ((sym _ _).mp (hAu _ hx))
  have hAblack (x y) (hx : x∈SA) (hy : y∈SA) : ¬R x y :=
    fun h => tri _ _ _ (hAu _ hx) h ((sym _ _).mp (hAu _ hy))
  have hBblack (x y) (hx : x∈SB) (hy : y∈SB) : ¬R x y :=
    fun h => tri _ _ _ (hBv _ hx) h ((sym _ _).mp (hBv _ hy))

  have hh : ((((Finset.univ.map A) ×ˢ (Finset.univ.map B)).filter
      (fun k => R k.1 k.2))).card=8 := by
    rw [hAexact,hBexact]
    exact hmu
  have haBlack (i : Fin 7) : ¬R v (A i) := fun h =>
    tri _ _ _ ((sym _ _).mp huv) (hAu _ (eA i).property) ((sym _ _).mp h)
  have hbBlack (i : Fin 7) : ¬R u (B i) := fun h =>
    tri _ _ _ huv (hBv _ (eB i).property) ((sym _ _).mp h)
  obtain ⟨f,g,hf,hg,a,b,k,hab,ha,hb,hC,hdesc⟩ := R39EightLayout.actual_cross_eight_layout R u v A B
    (fun i j => hDisj _ _ (eA i).property (eB j).property)
    (fun i j => hAblack _ _ (eA i).property (eA j).property)
    (fun i j => hBblack _ _ (eB i).property (eB j).property) sym huv
    (fun i => (sym _ _).mp (hAu _ (eA i).property))
    (fun i => (sym _ _).mp (hBv _ (eB i).property))
    (fun i => hAv _ (eA i).property) (fun i => hBu _ (eB i).property)
    haBlack hbBlack hcap h9 hh
  rw [hAexact] at hf
  rw [hBexact] at hg
  have hfm (i) : f i∈SA := (hf _).mpr ⟨i,rfl⟩
  have hgm (i) : g i∈SB := (hg _).mpr ⟨i,rfl⟩
  let E := sideTotal f g (fun i j => hDisj _ _ (hfm i) (hgm j))
  let e := endpoint7 E
  have hroot (k : Vert) : (R (E k) u ↔ k.2=false) ∧ (R (E k) v ↔ k.2=true) := by
    rcases k with ⟨i,b⟩
    cases b
    · change (R (f i) u ↔ false=false) ∧ (R (f i) v ↔ false=true)
      have ha := (sym _ _).mp (hAu _ (hfm i))
      have hb : ¬R (f i) v := fun h => tri _ _ _ ha huv ((sym _ _).mp h)
      simp [ha,hb]
    · change (R (g i) u ↔ true=false) ∧ (R (g i) v ↔ true=true)
      have hb := (sym _ _).mp (hBv _ (hgm i))
      have ha : ¬R (g i) u := fun h => tri _ _ _ h huv ((sym _ _).mp hb)
      simp [ha,hb]
  have heu (k : Vert) : E k≠u := by
    rcases k with ⟨i,b⟩
    cases b
    · exact fun h => irr u (h ▸ (hroot (i,false)).1.mpr rfl)
    · exact hBu _ (hgm i)
  have hev (k : Vert) : E k≠v := by
    rcases k with ⟨i,b⟩
    cases b
    · exact hAv _ (hfm i)
    · exact fun h => irr v (h ▸ (hroot (i,true)).2.mpr rfl)

  have hC' : (Finset.univ.filter (fun p : Slot × Slot => R (f p.1) (g p.2))) =
      matchingSix∪{a,b} := by
    change (Finset.univ.filter (fun p : Slot × Slot => R (f p.1) (g p.2))) =
      insert a (insert b matchingSix) at hC
    rw [hC]
    ext z
    simp [or_assoc,or_comm,or_left_comm]
  have edge (x y : Vert) : R (E x) (E y) ↔ Adj (matchingSix∪{a,b}) x y := by
    rw [←hC']
    exact actual_adj R f g _ (fun i j => hAblack _ _ (hfm i) (hfm j))
      (fun i j => hBblack _ _ (hgm i) (hgm j)) sym x y
  have hdeg : (∀ x : Slot, ((matchingSix∪{a,b}).filter (fun p => p.1=x)).card≤2) ∧
      (∀ x : Slot, ((matchingSix∪{a,b}).filter (fun p => p.2=x)).card≤2) := by
    rw [←hC']
    exact R39EightTrue.indexed_row_cap R u v f g sym ((sym _ _).mp huv) huv
      (fun x => (hroot (x,false)).1.mpr rfl) (fun x => (hroot (x,true)).2.mpr rfl)
      (fun x => hev (x,false)) (fun x => heu (x,true))
      (fun x h => Bool.noConfusion ((hroot (x,false)).2.mp ((sym _ _).mp h)))
      (fun x h => Bool.noConfusion ((hroot (x,true)).1.mp ((sym _ _).mp h))) hcap
  have hpos (x y : V) (hx : x≠y) (hn : ¬R x y) : ∃ z, R x z ∧ R y z := by
    let yy : R39CrossActual.RootBlack R x := ⟨y,hx.symm,fun h => hn ((sym _ _).mp h)⟩
    have hreg (a : V) : (Finset.univ.filter (fun z : V => R z a)).card=8 := by
      simpa only [sym a] using h8 a
    have hp := R39Range.cross_label_positive R x sym tri hreg h9 yy
    change 1≤((R39CrossActual.rootRed R x).filter (fun z => R z y)).card at hp
    obtain ⟨z,hz⟩ := Finset.card_pos.mp hp
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hz
    exact ⟨z,(Finset.mem_filter.mp h1).2,(sym _ _).mp h2⟩
  have hgood := R39EightReduce.actual_eight_only_three_indexed R u v E a b k hdesc hab ha hb hdeg
    huv' heu hev h36 hroot h8 sym irr tri h9 hcap hpos edge
  exact ⟨E,hf,hg,a,b,k,hab,ha,hb,hdesc,hgood,edge⟩

#print axioms actual_eight_edge_only_three
end R39EightMaster
