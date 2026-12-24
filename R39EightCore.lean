module
public import R39EightDeg
public import R39EightLayout
public import R39EightGeometry
@[expose] public section


namespace R39EightCore
open R39MuNames R39LowClassification R39MuStraight
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

noncomputable def avoidTwo (i j : Fin 6) (hij : i≠j) :
    {f : Fin 4 ↪ Fin 6 // ∀ k, f k≠i ∧ f k≠j} := by
  classical
  let I : Finset (Fin 6) := Finset.univ \ {i,j}
  have hI : I.card=4 := by simp [I,Finset.card_sdiff,Finset.card_pair,hij]
  have hc : Fintype.card (Fin 4) ≤ Fintype.card {k : Fin 6 // k∈I} := by simp [hI]
  let f := Classical.choice (Function.Embedding.nonempty_of_card_le hc)
  exact ⟨f.trans ⟨Subtype.val,Subtype.val_injective⟩,fun k => by
    have hh := (Finset.mem_sdiff.mp (f k).property).2
    simpa [I,not_or] using hh⟩

theorem indexed_core_cover (C : Finset (Slot × Slot)) (E : Vert ↪ V)
    (edge : ∀ a b, R (E a) (E b) ↔ Adj C a b)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (m : ℕ) (J : Fin m ↪ Fin 6) (S : Finset Vert) (W : Finset V)
    (wOut : ∀ w∈W, ∀ k, w≠E k)
    (h8 : S.card+m=8)
    (hSJ : ∀ i b, (some (J i),b)∉S)
    (hS : ∀ a∈S, ∀ b∈S, ¬Adj C a b)
    (hCross : ∀ a∈S, ∀ i b, ¬Adj C a (some (J i),b))
    (hOff : ∀ i j b c, i≠j → ¬Adj C (some (J i),b) (some (J j),c))
    (hMate : ∀ i, Adj C (some (J i),false) (some (J i),true)) :
    ∀ w∈W, ∃ a∈S, R w (E a) := by
  classical
  intro w hw
  let F : Fin m × Bool ↪ Vert := ⟨fun k => (some (J k.1),k.2), by
    intro a b h
    exact Prod.ext (J.injective (Option.some.inj (congrArg (fun p : Vert => p.1) h)))
      (congrArg (fun p : Vert => p.2) h)⟩
  let e := F.trans E
  let T := S.map E
  have hi (x : V) (hx : x∈T) : ∃ a∈S, E a=x := Finset.mem_map.mp hx
  have hh : ∃ x∈T, R w x := by
    apply R39SmallShapes.actual_independent_core_hit R sym irr tri h9 m e T w
    · simpa [T] using h8
    · intro hT
      obtain ⟨a,_,rfl⟩ := hi w hT
      exact wOut _ hw a rfl
    · exact fun i b => wOut _ hw _
    · intro a ha b hb
      obtain ⟨aa,haa,hEqA⟩ := hi a ha
      obtain ⟨bb,hbb,hEqB⟩ := hi b hb
      subst a; subst b
      exact fun h => hS aa haa bb hbb ((edge _ _).mp h)
    · intro i b h
      obtain ⟨a,ha,he⟩ := hi _ h
      have h' : a=(some (J i),b) := E.injective he
      exact hSJ i b (h' ▸ ha)
    · exact fun i j b c hn h => hOff i j b c hn ((edge _ _).mp h)
    · exact fun i => (edge _ _).mpr (hMate i)
    · intro a ha i b hac
      obtain ⟨aa,haa,hEqA⟩ := hi a ha
      subst a
      exact hCross aa haa i b ((edge _ _).mp hac)
  obtain ⟨x,hx,hr⟩ := hh
  obtain ⟨a,ha,rfl⟩ := hi x hx
  exact ⟨a,ha,hr⟩

#print axioms indexed_core_cover
end R39EightCore
namespace R39EightCore
open R39MuNames R39LowClassification R39MuStraight
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

def hot (H : Finset (Fin 6)) (s : Slot) : Prop :=
  s=none ∨ ∃ i∈H, s=some i

theorem cold_not_hot (H : Finset (Fin 6)) (i : Fin 6) (hi : i∉H) :
    ¬hot H (some i) := by
  simp [hot,hi,eq_comm]

theorem hot_core_cover (C X : Finset (Slot × Slot)) (E : Vert ↪ V)
    (edge : ∀ a b, R (E a) (E b) ↔ Adj C a b)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (H : Finset (Fin 6)) (hC : C=matchingSix∪X)
    (hX : ∀ p∈X, hot H p.1 ∧ hot H p.2)
    (m : ℕ) (J : Fin m ↪ Fin 6) (hj : ∀ t, J t∉H)
    (S : Finset Vert) (W : Finset V) (wOut : ∀ w∈W, ∀ k, w≠E k)
    (hc : S.card+m=8) (hSH : ∀ a∈S, hot H a.1)
    (hS : ∀ a∈S, ∀ b∈S, ¬Adj C a b) :
    ∀ w∈W, ∃ a∈S, R w (E a) := by
  have hhotCold (a : Slot) (i : Fin m) (ha : hot H a) :
      (a,some (J i))∉C ∧ (some (J i),a)∉C := by
    have hcold := cold_not_hot H (J i) (hj i)
    constructor <;> intro hm <;> rw [hC] at hm
    · rcases Finset.mem_union.mp hm with h|h
      · exact hcold (((mem_matchingSix _ _).mp h).1 ▸ ha)
      · exact hcold (hX _ h).2
    · rcases Finset.mem_union.mp hm with h|h
      · exact hcold (((mem_matchingSix _ _).mp h).1.symm ▸ ha)
      · exact hcold (hX _ h).1
  apply indexed_core_cover R C E edge sym irr tri h9 m J S W wOut hc _ hS _ _ _
  · intro i b hi
    exact cold_not_hot H _ (hj i) (hSH _ hi)
  · rintro ⟨a,t⟩ ha i b
    have h := hhotCold a i (hSH _ ha)
    cases t <;> cases b <;> simp [Adj,h.1,h.2]
  · intro i j b c hne
    have hh : J i≠J j := fun h => hne (J.injective h)
    have hcoldI := cold_not_hot H (J i) (hj i)
    have hcoldJ := cold_not_hot H (J j) (hj j)
    have hx1 : (some (J i),some (J j))∉X := fun h => hcoldI (hX _ h).1
    have hx2 : (some (J j),some (J i))∉X := fun h => hcoldJ (hX _ h).1
    cases b <;> cases c <;> simp [Adj,hC,hx1,hx2,hh,Ne.symm hh]
  · intro i
    simp [Adj,hC]

#print axioms hot_core_cover
end R39EightCore
namespace R39EightCore
noncomputable def avoid (H : Finset (Fin 6)) (m : ℕ) (hm : H.card+m=6) :
    {f : Fin m ↪ Fin 6 // ∀ k, f k∉H} := by
  classical
  let I : Finset (Fin 6) := Finset.univ \ H
  have hI : I.card=m := by
    have h : I.card=6-H.card := by simp [I,Finset.card_sdiff]
    omega
  have hc : Fintype.card (Fin m) ≤ Fintype.card {k : Fin 6 // k∈I} := by simp [hI]
  let f := Classical.choice (Function.Embedding.nonempty_of_card_le hc)
  exact ⟨f.trans ⟨Subtype.val,Subtype.val_injective⟩,fun k =>
    (Finset.mem_sdiff.mp (f k).property).2⟩
end R39EightCore
