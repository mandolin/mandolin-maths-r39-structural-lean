module
public import R39EightEnv
public import R39EightBad
@[expose] public section


namespace R39EightBadActual
open R39MuNames R39LowClassification R39MuStraight R39EightEnv R39EightCapacities
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem isolate_pair_meets_outside (u v : V) (E : Vert ↪ V)
    (C : Finset (Slot × Slot))
    (sym : ∀ a b, R a b ↔ R b a)
    (hroot : ∀ k : Vert, (R (E k) u ↔ k.2=false) ∧ (R (E k) v ↔ k.2=true))
    (hpos : ∀ x y, x≠y → ¬R x y → ∃ z, R x z ∧ R y z)
    (edge : ∀ a b, R (E a) (E b) ↔ Adj C a b)
    (hisolate : ∀ t, ¬Adj C (none,false) t) :
    (extRed R (outsideSet u v E) (E (none,false)) ∩
      extRed R (outsideSet u v E) (E (none,true))).Nonempty := by
  let a := E (none,false)
  let b := E (none,true)
  have hne : a≠b := fun h => Bool.noConfusion (congrArg (fun k : Vert => k.2) (E.injective h))
  have hb : ¬R a b := fun h => hisolate _ ((edge _ _).mp h)
  obtain ⟨z,ha,hb⟩ := hpos a b hne hb
  have hu : z≠u := by
    rintro rfl
    have h := (hroot (none,true)).1.mp hb
    cases h
  have hv : z≠v := by
    rintro rfl
    have h := (hroot (none,false)).2.mp ha
    cases h
  have hE (k : Vert) : z≠E k := by
    rintro rfl
    exact hisolate k ((edge _ _).mp ha)
  have hw := (mem_outsideSet u v E z).mpr ⟨hu,hv,hE⟩
  exact ⟨z,Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hw,(sym _ _).mp ha⟩,
    Finset.mem_filter.mpr ⟨hw,(sym _ _).mp hb⟩⟩⟩

theorem actual_two_p3_outside_no (u v : V) (E : Vert ↪ V) (i j : Fin 6) (hij : i≠j)
    (huv : u≠v) (heu : ∀ k, E k≠u) (hev : ∀ k, E k≠v)
    (hroot : ∀ k : Vert, (R (E k) u ↔ k.2=false) ∧ (R (E k) v ↔ k.2=true))
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (hcap : ∀ x y, x≠y → ¬R x y →
      (Finset.univ.filter (fun z => R x z ∧ R y z)).card≤3)
    (edge : ∀ a b, R (E a) (E b) ↔
      Adj (matchingSix∪{(none,some i),(some j,none)}) a b) :
    False := by
  let W := outsideSet u v E
  let C := matchingSix∪{(none,some i),(some j,none)}
  have hx : (Finset.univ.filter (Adj C (some i,true))) = {(none,false),(some i,false)} := by
    ext ⟨a,b⟩
    cases a <;> cases b <;> simp [C,Adj,Prod.mk.injEq,hij,Ne.symm hij]
  have h := exact_outer_card R u v E C huv heu hev hroot h8 sym edge (some i,true)
  rw [hx] at h
  simp at h
  have hh : (extRed R W (E (some i,true))).card=5 := by omega
  apply R39EightBad.actual_two_p3_slots_no R E i j hij W
    (fun w hw => ((mem_outsideSet u v E w).mp hw).2.2) sym irr tri h9 edge hh
  · exact same_side_overlap R u v E sym hroot hcap (some i) none true (by simp)
      (by rw [edge]; simp [Adj])
  · exact same_side_overlap R u v E sym hroot hcap (some i) (some j) true (by simp [hij])
      (by rw [edge]; simp [Adj])

theorem actual_p3p4_outside_no (u v : V) (E : Vert ↪ V) (i j k : Fin 6)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (huv : u≠v) (heu : ∀ k, E k≠u) (hev : ∀ k, E k≠v)
    (hroot : ∀ k : Vert, (R (E k) u ↔ k.2=false) ∧ (R (E k) v ↔ k.2=true))
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (hcap : ∀ x y, x≠y → ¬R x y →
      (Finset.univ.filter (fun z => R x z ∧ R y z)).card≤3)
    (edge : ∀ a b, R (E a) (E b) ↔
      Adj (matchingSix∪{(none,some i),(some j,some k)}) a b) :
    False := by
  let W := outsideSet u v E
  let C := matchingSix∪{(none,some i),(some j,some k)}
  have hx : (Finset.univ.filter (Adj C (some i,true))) = {(none,false),(some i,false)} := by
    ext ⟨a,b⟩
    cases a <;> cases b <;> simp [C,Adj,Prod.mk.injEq,hik,Ne.symm hik]
  have h := exact_outer_card R u v E C huv heu hev hroot h8 sym edge (some i,true)
  rw [hx] at h
  simp at h
  have hh : (extRed R W (E (some i,true))).card=5 := by omega
  apply R39EightBad.actual_p3p4_slots_no R E i j k hij hik hjk W
    (fun w hw => ((mem_outsideSet u v E w).mp hw).2.2) sym irr tri h9 edge hh
  · exact same_side_overlap R u v E sym hroot hcap (some i) none true (by simp)
      (by rw [edge]; simp [Adj])
  · exact same_side_overlap R u v E sym hroot hcap (some i) (some j) true (by simp [hij])
      (by rw [edge]; simp [Adj])

#print axioms isolate_pair_meets_outside
#print axioms actual_two_p3_outside_no
#print axioms actual_p3p4_outside_no
end R39EightBadActual
