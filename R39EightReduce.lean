module
public import R39EightBadActual
@[expose] public section


namespace R39EightReduce
open R39MuNames R39LowClassification R39MuStraight R39EightEnv R39EightTwoExtras R39EightCapacities
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

def swapSides : Vert ↪ Vert := ⟨fun p => (p.1,!p.2), by
  intro a b h
  have h' := congrArg (fun p : Vert => (p.1,!p.2)) h
  change (a.1,!(!a.2))=(b.1,!(!b.2)) at h'
  simpa using h'⟩

theorem adj_transpose (a b : Slot × Slot) (x y : Vert) :
    Adj (matchingSix∪{a,b}) (swapSides x) (swapSides y) ↔
    Adj (matchingSix∪{a.swap,b.swap}) x y := by
  rcases x with ⟨x,p⟩; rcases y with ⟨y,q⟩; rcases a with ⟨a1,a2⟩; rcases b with ⟨b1,b2⟩
  cases p <;> cases q <;> simp [Adj,swapSides,Prod.mk.injEq,and_comm,eq_comm] <;> grind

theorem extra_positions_distinct (i j k n : Fin 6)
    (hM : (some i,some j)∉matchingSix) (hN : (some k,some n)∉matchingSix)
    (hDiff : ((some i,some j) : Slot×Slot)≠(some k,some n))
    (hdg : let C := matchingSix∪{(some i,some j),(some k,some n)};
      (∀ x : Slot,(C.filter (fun p => p.1=x)).card≤2) ∧
      (∀ x : Slot,(C.filter (fun p => p.2=x)).card≤2)) :
    i≠k ∧ j≠n := by
  have hij : i≠j := by simpa using hM
  have hkn : k≠n := by simpa using hN
  constructor
  · intro h
    subst k
    have hjn : j≠n := fun h => hDiff (by simp [h])
    let C : Finset (Slot×Slot) := matchingSix∪{(some i,some j),(some i,some n)}
    have hsub : ({(some i,some i),(some i,some j),(some i,some n)} : Finset (Slot×Slot)) ⊆
        C.filter (fun p => p.1=some i) := by
      intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl <;> simp [C]
    have hc : ({(some i,some i),(some i,some j),(some i,some n)} :
        Finset (Slot×Slot)).card=3 := by simp [Finset.card_insert_of_notMem,Prod.mk.injEq,hij,hkn,hjn]
    have hh := (Finset.card_le_card hsub).trans (hdg.1 (some i))
    omega
  · intro h
    subst n
    have hik : i≠k := fun h => hDiff (by simp [h])
    let C : Finset (Slot×Slot) := matchingSix∪{(some i,some j),(some k,some j)}
    have hsub : ({(some j,some j),(some i,some j),(some k,some j)} : Finset (Slot×Slot)) ⊆
        C.filter (fun p => p.2=some j) := by
      intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl <;> simp [C]
    have hc : ({(some j,some j),(some i,some j),(some k,some j)} :
        Finset (Slot×Slot)).card=3 := by
      simp [Finset.card_insert_of_notMem,Prod.mk.injEq,Ne.symm hij,Ne.symm hkn,hik]
    have hh := (Finset.card_le_card hsub).trans (hdg.2 (some j))
    omega

set_option maxHeartbeats 1600000 in
theorem actual_eight_only_three_indexed (u v : V) (E : Vert ↪ V)
    (a b : Slot × Slot) (k : Kind)
    (hdesc : TwoDescription a b k)
    (hab : a≠b) (ha : a∉matchingSix) (hb : b∉matchingSix)
    (hdeg : let C := matchingSix∪{a,b};
      (∀ x : Slot,(C.filter (fun p => p.1=x)).card≤2) ∧
      (∀ x : Slot,(C.filter (fun p => p.2=x)).card≤2))
    (huv : u≠v) (heu : ∀ k, E k≠u) (hev : ∀ k, E k≠v)
    (h36 : Fintype.card V=36)
    (hroot : ∀ k : Vert, (R (E k) u ↔ k.2=false) ∧ (R (E k) v ↔ k.2=true))
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (hcap : ∀ x y, x≠y → ¬R x y →
      (Finset.univ.filter (fun z => R x z ∧ R y z)).card≤3)
    (hpos : ∀ x y, x≠y → ¬R x y → ∃ z, R x z ∧ R y z)
    (edge : ∀ x y, R (E x) (E y) ↔ Adj (matchingSix∪{a,b}) x y) :
    k=.p4 ∨ k=.p5 ∨ k=.p6 := by
  classical
  let W := outsideSet u v E
  have wOut (w : V) (hw : w∈W) := ((mem_outsideSet u v E w).mp hw).2.2
  have h20 : W.card=20 := outside_twenty u v E huv heu hev h36
  have hiso (b : Bool) : (extRed R W (E (none,b))).card≤7 := by
    have h := exact_outer_card R u v E _ huv heu hev hroot h8 sym edge (none,b)
    change (extRed R W (E (none,b))).card + _ = 7 at h
    omega
  have swapExtra (x y : Slot×Slot) : ({x,y} : Finset (Slot×Slot))={y,x} := by
    ext k; simp [or_comm]
  cases k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exfalso
    obtain ⟨i,j,hn,h⟩ := hdesc
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact R39EightBadActual.actual_two_p3_outside_no R u v E i j hn
        huv heu hev hroot h8 sym irr tri h9 hcap edge
    · rw [swapExtra] at edge
      exact R39EightBadActual.actual_two_p3_outside_no R u v E i j hn
        huv heu hev hroot h8 sym irr tri h9 hcap edge
  · exfalso
    obtain ⟨i,j,k,hij,hik,h⟩ := hdesc
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact R39EightBadActual.actual_p3p4_outside_no R u v E i j k hij hik
        (by simpa using hb) huv heu hev hroot h8 sym irr tri h9 hcap edge
    · rw [swapExtra] at edge
      exact R39EightBadActual.actual_p3p4_outside_no R u v E i j k hij hik
        (by simpa using ha) huv heu hev hroot h8 sym irr tri h9 hcap edge
    · let E' := swapSides.trans E
      have edge' (x y : Vert) : R (E' x) (E' y) ↔
          Adj (matchingSix∪{(none,some i),(some k,some j)}) x y :=
        (edge _ _).trans (adj_transpose _ _ _ _)
      have hroot' (x : Vert) : (R (E' x) v ↔ x.2=false) ∧ (R (E' x) u ↔ x.2=true) := by
        rcases x with ⟨x,b⟩
        have h := hroot (x,!b)
        cases b <;> simpa [E',swapSides] using And.comm.mp h
      exact R39EightBadActual.actual_p3p4_outside_no R v u E' i k j hik hij
        (by simpa [eq_comm] using hb) huv.symm (fun _ => hev _) (fun _ => heu _)
        hroot' h8 sym irr tri h9 hcap edge'
    · rw [swapExtra] at edge
      let E' := swapSides.trans E
      have edge' (x y : Vert) : R (E' x) (E' y) ↔
          Adj (matchingSix∪{(none,some i),(some k,some j)}) x y :=
        (edge _ _).trans (adj_transpose _ _ _ _)
      have hroot' (x : Vert) : (R (E' x) v ↔ x.2=false) ∧ (R (E' x) u ↔ x.2=true) := by
        rcases x with ⟨x,b⟩
        have h := hroot (x,!b)
        cases b <;> simpa [E',swapSides] using And.comm.mp h
      exact R39EightBadActual.actual_p3p4_outside_no R v u E' i k j hik hij
        (by simpa [eq_comm] using ha) huv.symm (fun _ => hev _) (fun _ => heu _)
        hroot' h8 sym irr tri h9 hcap edge'
  · exfalso
    obtain ⟨hh1,hh2,h1,h2⟩ := hdesc
    rcases a with ⟨i,j⟩; rcases b with ⟨k,n⟩
    rcases i with _|i <;> rcases j with _|j <;> rcases k with _|k <;> rcases n with _|n
    all_goals try simp [both] at hh1 hh2
    have hij : i≠j := by simpa using ha
    have hkn : k≠n := by simpa using hb
    have hin : i≠n := fun h => h1 (congrArg some h)
    have hjk : j≠k := fun h => h2 (congrArg some h)
    obtain ⟨hik,hjn⟩ := extra_positions_distinct i j k n ha hb hab hdeg
    have hmeet := R39EightBadActual.isolate_pair_meets_outside R u v E _ sym hroot hpos edge
      (by rintro ⟨x,b⟩; cases b <;> simp [Adj,Prod.mk.injEq])
    exact R39EightBad.actual_two_p4_slots_no R E i j k n hij hik hin hjk hjn hkn
      W wOut sym irr tri h9 edge h20 hiso hmeet hcap
  · exfalso
    obtain ⟨hh1,hh2,h1,h2⟩ := hdesc
    rcases a with ⟨i,j⟩; rcases b with ⟨k,n⟩
    rcases i with _|i <;> rcases j with _|j <;> rcases k with _|k <;> rcases n with _|n
    all_goals try simp [both] at hh1 hh2
    have hij : i≠j := by simpa using ha
    change some i=some n at h1
    change some j=some k at h2
    have hn := Option.some.inj h1
    have hk := Option.some.inj h2
    subst n; subst k
    exact R39EightBad.actual_c4_slots_no R E i j hij W wOut sym irr tri h9 edge h20 hiso

#print axioms actual_eight_only_three_indexed
end R39EightReduce
