module
public import R39MuBridge
public import R39MuP3
public import R39MuP4
public import R39MuCapacity
@[expose] public section


namespace R39MuMaster
open R39MuNames R39LowClassification R39MuStraight
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

/-- Appendix A's low-edge exclusion, on an actual 36-point graph.
No extra assumptions of six-match existence, shape, or outside capacities. -/
theorem actual_mu_at_least_eight (u v : V)
    (h36 : Fintype.card V=36) (huv : R u v)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (h8 : ∀ x, (Finset.univ.filter (R x)).card = 8)
    (hcap : ∀ x y, x≠y → ¬R x y →
      (Finset.univ.filter (fun z => R x z ∧ R y z)).card≤3) :
    8 ≤ (((((Finset.univ.filter (R u)).erase v) ×ˢ
      ((Finset.univ.filter (R v)).erase u)).filter (fun k => R k.1 k.2))).card := by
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
  by_contra! hlt
  have hh : ((((Finset.univ.map A) ×ˢ (Finset.univ.map B)).filter
      (fun k => R k.1 k.2))).card≤7 := by
    rw [hAexact,hBexact]
    exact Nat.le_of_lt_succ hlt
  obtain ⟨f,g,hf,hg,H⟩ := R39MuBridge.actual_cross_at_most_seven_layout R A B
    (fun i j => hDisj _ _ (eA i).property (eB j).property)
    (fun i j => hAblack _ _ (eA i).property (eA j).property)
    (fun i j => hBblack _ _ (eB i).property (eB j).property) sym h9 hh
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
  have hblack (w : V) (hu : w≠u) (hv : w≠v) (hw : ∀ k, w≠E k) :
      ¬R w u ∧ ¬R w v := by
    constructor
    · intro h
      obtain ⟨i,hi⟩ := (hf w).mp
        (Finset.mem_erase.mpr ⟨hv,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(sym _ _).mp h⟩⟩)
      exact hw (i,false) hi.symm
    · intro h
      obtain ⟨i,hi⟩ := (hg w).mp
        (Finset.mem_erase.mpr ⟨hu,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(sym _ _).mp h⟩⟩)
      exact hw (i,true) hi.symm
  let W := Finset.univ.map (⟨Subtype.val,Subtype.val_injective⟩ :
    R39MatchingActual.Outside u v e ↪ V)
  have h20 : W.card=20 := by
    simp only [W,Finset.card_map,Finset.card_univ]
    exact R39MatchingActual.outside_twenty u v e huv' (fun k => heu _) (fun k => hev _) h36
  have out (w : V) (hw : w∈W) : w≠u ∧ w≠v ∧ ∀ k, w≠E k := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hw
    exact ⟨x.property.1,x.property.2.1,(endpoint7_cover E x.val).mp x.property.2.2⟩
  have wn (k : Vert) : E k∉W := fun h => (out _ h).2.2 k rfl
  have ru : u∉W := fun h => (out _ h).1 rfl
  have rv : v∉W := fun h => (out _ h).2.1 rfl
  have h7 (k : Vert) : (W.filter (fun w => R w (E k))).card≤7 := by
    rcases k with ⟨i,b⟩
    cases b
    · exact R39MuCapacity.root_neighbor_seven_cap R W _ u ru ((hroot _).1.mpr rfl) sym (h8 _)
    · exact R39MuCapacity.root_neighbor_seven_cap R W _ v rv ((hroot _).2.mpr rfl) sym (h8 _)
  have h6 (k k' : Vert) (hr : R (E k) (E k')) :
      (W.filter (fun w => R w (E k))).card≤6 := by
    rcases k with ⟨i,b⟩
    cases b
    · exact R39MuCapacity.root_and_matched_neighbor_six_cap R W _ u _ ru (wn _)
        (Ne.symm (heu _)) ((hroot _).1.mpr rfl) hr sym (h8 _)
    · exact R39MuCapacity.root_and_matched_neighbor_six_cap R W _ v _ rv (wn _)
        (Ne.symm (hev _)) ((hroot _).2.mpr rfl) hr sym (h8 _)
  let C := Finset.univ.filter (fun p : Slot × Slot => R (f p.1) (g p.2))
  have edge (a b : Vert) : R (E a) (E b) ↔ Adj C a b :=
    actual_adj R f g _ (fun i j => hAblack _ _ (hfm i) (hfm j))
      (fun i j => hBblack _ _ (hgm i) (hgm j)) sym a b
  change C=matchingSix ∨ C=insert (none,none) matchingSix ∨
    (∃ i : Fin 6, C=insert (none,some i) matchingSix) ∨
    (∃ i : Fin 6, C=insert (some i,none) matchingSix) ∨
    (∃ i j : Fin 6, i≠j ∧ C=insert (some i,some j) matchingSix) at H
  rcases H with h|h|⟨j,h⟩|⟨j,h⟩|⟨i,j,hij,h⟩
  · rw [h] at edge
    exact actual_case_six_pair_and_isolates_no R E edge sym irr tri h9 W
      (fun w hw => (out w hw).2.2) h20 (fun b => h7 (none,b))
  · rw [h] at edge
    exact actual_case_seven_perfect_no R u v E huv' heu hev h36 sym irr tri h9 h8 hroot hblack hcap edge
  · rw [h] at edge
    have hl0 : R (E (none,false)) (E (some j,true)) := (edge _ _).mpr (by simp [Adj])
    have hl1 : R (E (some j,false)) (E (some j,true)) := (edge _ _).mpr (by simp [Adj])
    exact R39MuP3.actual_case_p3_left_no R E j edge sym irr tri h9 W
      (fun w hw => (out w hw).2.2) h20 (fun b => h7 (none,b)) (h6 _ _ hl0) (h6 _ _ hl1)
  · rw [h] at edge
    let flip : Vert ↪ Vert := ⟨fun p => (p.1,!p.2), by
      intro a b H
      have H' := congrArg (fun p : Vert => (p.1,!p.2)) H
      change (a.1,!(!a.2)) = (b.1,!(!b.2)) at H'
      simpa using H'⟩
    let E' := flip.trans E
    have edge' (a b : Vert) : R (E' a) (E' b) ↔ Adj (insert (none,some j) matchingSix) a b := by
      rcases a with ⟨a,p⟩; rcases b with ⟨b,q⟩
      change R (E (a,!p)) (E (b,!q)) ↔ _
      rw [edge]
      cases p <;> cases q <;> simp [Adj,Prod.mk.injEq,eq_comm,and_comm] <;> grind
    have hl0 : R (E (none,true)) (E (some j,false)) := (edge _ _).mpr (by simp [Adj])
    have hl1 : R (E (some j,true)) (E (some j,false)) := (edge _ _).mpr (by simp [Adj])
    exact R39MuP3.actual_case_p3_left_no R E' j edge' sym irr tri h9 W
      (fun w hw k => (out w hw).2.2 _) h20 (fun b => h7 (none,!b)) (h6 _ _ hl0) (h6 _ _ hl1)
  · rw [h] at edge
    exact R39MuP4.actual_case_p4_no R E i j hij edge sym irr tri h9 W
      (fun w hw => (out w hw).2.2) h20 (fun b => h7 (none,b)) hcap

#print axioms actual_mu_at_least_eight
end R39MuMaster
