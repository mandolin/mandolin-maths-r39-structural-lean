module
public import R39P5CapacitySlots
public import R39LowRootP56
@[expose] public section


namespace R39SelectedRoot
open R39StarTop R39P56Support R39P56Root R39P56Tags R39BOneOverlap
open R39LowClassification R39EightTwoExtras R39MuNames R39StarSlot
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

structure ActualP5Capacity (u v : V) where
  E : Vert ↪ V
  i : Fin 6
  j : Fin 6
  ij : i≠j
  p : Slot
  q : Slot
  t : Slot
  path_slots : (p=some i ∧ q=none ∧ t=some j) ∨ (p=none ∧ q=some i ∧ t=some j)
  z : V
  hz : z=E (none,true)
  roots : u≠z ∧ ¬R u z ∧ R z v ∧ (∀ x, R u x → R z x → x=v)
  setup : Setup R (side R u v) (resid R u z) z
  left : ∀ x, x∈side R u v ↔ ∃ s, E (s,false)=x
  T : ∀ x, x∈block R u z v ↔ ∃ s : Fin 6, E (some s,true)=x
  double1 : tag R (side R u v) (E (some i,true))={E (p,false),E (q,false)}
  double2 : tag R (side R u v) (E (some j,true))={E (q,false),E (t,false)}
  singles : ∀ s : Fin 6, s≠i → s≠j →
    tag R (side R u v) (E (some s,true))={E (some s,false)}

theorem p5_build_right_capacity (u v : V) (E : Vert ↪ V) (C : Finset (Slot×Slot))
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8) (huv : R u v)
    (hA : ∀ y, y∈side R u v ↔ ∃ i, E (i,false)=y)
    (hB : ∀ y, y∈side R v u ↔ ∃ i, E (i,true)=y)
    (edge : ∀ x y, R (E x) (E y) ↔ Adj C x y)
    (i j : Fin 6) (hij : i≠j) (p q t : Slot)
    (slots : (p=some i ∧ q=none ∧ t=some j) ∨ (p=none ∧ q=some i ∧ t=some j))
    (iso : col C none=∅) (col1 : col C (some i)={p,q}) (col2 : col C (some j)={q,t})
    (cols : ∀ x : Fin 6, x≠i → x≠j → col C (some x)={some x}) :
    Nonempty (ActualP5Capacity R u v) := by
  have ed (s t : Slot) : R (E (s,false)) (E (t,true)) ↔ (s,t)∈C := by
    simpa [Adj] using edge (s,false) (t,true)
  have noRight : ∀ x∈side R u v, ¬R x (E (none,true)) := by
    intro x hx hr
    obtain ⟨s,rfl⟩ := (hA x).mp hx
    have hh : s∈col C none :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(ed s none).mp hr⟩
    rw [iso] at hh
    exact Finset.notMem_empty s hh
  let z := E (none,true)
  have hz : z∈side R v u := (hB z).mpr ⟨none,rfl⟩
  obtain ⟨hn,huz,hzv,huq,hsetup,_⟩ :=
    right_isolate_to_capacity_root R u v z sym irr tri h9 h8 huv hz noRight
  have T := block_eq_nonisolated_slot_image R u v E sym irr tri h9 h8 huv hB noRight
  have tagCol (x : Slot) : tag R (side R u v) (E (x,true)) = (col C x).map (leftEmbedding E) :=
    capacity_tag_column R u v E C sym hA ed x
  refine ⟨⟨E,i,j,hij,p,q,t,slots,z,rfl,⟨hn,huz,hzv,huq⟩,hsetup,hA,?_,?_,?_,?_⟩⟩
  · intro x
    rw [T]
    simp [Finset.mem_map] <;> rfl
  · rw [tagCol,col1]
    simp [leftEmbedding] <;> rfl
  · rw [tagCol,col2]
    simp [leftEmbedding] <;> rfl
  · intro x hx hx'
    rw [tagCol,cols x hx hx']
    rfl

theorem actual_p5_capacity_input (u v : V)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (huv : R u v) (H : ActualKind R u v .p5) :
    Nonempty (ActualP5Capacity R u v) ∨ Nonempty (ActualP5Capacity R v u) := by
  obtain ⟨E,hA,hB,a,b,_,ha,hb,hd,edge⟩ := H
  let F : Vert ↪ V := R39EightReduce.swapSides.trans E
  have fA (x : V) : x∈side R v u ↔ ∃ i, F (i,false)=x := by
    simpa [F,R39EightReduce.swapSides] using hB x
  have fB (x : V) : x∈side R u v ↔ ∃ i, F (i,true)=x := by
    simpa [F,R39EightReduce.swapSides] using hA x
  have ef (x y : Vert) : R (F x) (F y) ↔ Adj (M a.swap b.swap) x y :=
    (edge _ _).trans (R39EightReduce.adj_transpose a b x y)
  have gen (u v : V) (huv : R u v) (E : Vert ↪ V)
      (A : ∀ y, y∈side R u v ↔ ∃ i, E (i,false)=y)
      (B : ∀ y, y∈side R v u ↔ ∃ i, E (i,true)=y)
      (a b : Slot×Slot) (g : ∀ x y, R (E x) (E y) ↔ Adj (M a b) x y)
      (i j : Fin 6) (hij : i≠j)
      (mode : a=(none,some i) ∧ b=(none,some j) ∨
        a=(none,some i) ∧ b=(some i,some j) ∨
        b=(none,some i) ∧ a=(some i,some j)) :
      Nonempty (ActualP5Capacity R u v) := by
    rcases mode with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · obtain ⟨h0,h1,h2,h3⟩ := p5_columns_star i j hij
      exact p5_build_right_capacity R u v E _ sym irr tri h9 h8 huv A B g i j hij
        (some i) none (some j) (Or.inl ⟨rfl,rfl,rfl⟩) h0 (by rw [h1,Finset.pair_comm]) h2 h3
    · obtain ⟨h0,h1,h2,h3⟩ := p5_columns_chain i j hij
      exact p5_build_right_capacity R u v E _ sym irr tri h9 h8 huv A B g i j hij
        none (some i) (some j) (Or.inr ⟨rfl,rfl,rfl⟩) h0 h1 h2 h3
    · have heq : M (some i,some j) (none,some i)=M (none,some i) (some i,some j) :=
        congrArg (fun C : Finset (Slot×Slot) => matchingSix ∪ C) (Finset.pair_comm _ _)
      simp only [heq] at g
      obtain ⟨h0,h1,h2,h3⟩ := p5_columns_chain i j hij
      exact p5_build_right_capacity R u v E _ sym irr tri h9 h8 huv A B g i j hij
        none (some i) (some j) (Or.inr ⟨rfl,rfl,rfl⟩) h0 h1 h2 h3
  obtain ⟨i,j,k,hij,H⟩ := hd
  have hvu := (sym _ _).mp huv
  rcases H with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨hki,H⟩
  · exact Or.inl (gen u v huv E hA hB _ _ edge i j hij (Or.inl ⟨rfl,rfl⟩))
  · exact Or.inr (gen v u hvu F fA fB _ _ ef i j hij (Or.inl ⟨rfl,rfl⟩))
  · rcases H with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl (gen u v huv E hA hB _ _ edge i k hki.symm (Or.inr (Or.inl ⟨rfl,rfl⟩)))
    · exact Or.inl (gen u v huv E hA hB _ _ edge i k hki.symm (Or.inr (Or.inr ⟨rfl,rfl⟩)))
    · exact Or.inr (gen v u hvu F fA fB _ _ ef i k hki.symm (Or.inr (Or.inl ⟨rfl,rfl⟩)))
    · exact Or.inr (gen v u hvu F fA fB _ _ ef i k hki.symm (Or.inr (Or.inr ⟨rfl,rfl⟩)))

#print axioms actual_p5_capacity_input
end R39SelectedRoot
