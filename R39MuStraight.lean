module
public import R39MuIndexedCore
public import R39MuCapacity
public import R39MatchingClosure
@[expose] public section


namespace R39MuStraight
open R39MuNames R39LowClassification
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

@[simp] theorem mem_matchingSix (x y : Slot) :
    (x,y)∈matchingSix ↔ x=y ∧ x≠none := by
  constructor
  · intro h
    obtain ⟨i,_,he⟩ := Finset.mem_map.mp h
    have h1 : some i=x := congrArg Prod.fst he
    have h2 : some i=y := congrArg Prod.snd he
    exact ⟨h1.symm.trans h2,by rw [←h1]; simp⟩
  · rintro ⟨rfl,h⟩
    cases x with
    | none => exact (h rfl).elim
    | some i => exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem straight_none_none (x y : Slot) :
    (x,y)∈insert (none,none) matchingSix ↔ x=y := by
  cases x <;> cases y <;> simp [Finset.mem_insert,Prod.mk.injEq]

theorem actual_case_six_pair_and_isolates_no (E : Vert ↪ V)
    (edge : ∀ a b, R (E a) (E b) ↔ Adj matchingSix a b)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (W : Finset V) (wOut : ∀ w∈W, ∀ k, w≠E k)
    (h20 : W.card=20)
    (hiso : ∀ b : Bool, (W.filter (fun w => R w (E (none,b)))).card≤7) : False := by
  let S : Finset Vert := {(none,false),(none,true)}
  apply R39MuIndexedCore.exclude_core R matchingSix E edge sym irr tri h9 6
    (Function.Embedding.refl _) S W wOut h20
    (by simp [S,Finset.card_pair]) _ _ _ _ _ (fun _ => 7) _ (by simp [S,Finset.card_pair])
  · intro i b
    simp [S,Prod.mk.injEq]
  · intro a ha b hb
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [Adj]
  · intro a ha i b
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl <;> cases b <;> simp [Adj]
  · intro i j b c h
    cases b <;> cases c <;> simp [Adj,h,Ne.symm h]
  · intro i
    simp [Adj]
  · intro a ha
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact hiso false
    · exact hiso true

theorem actual_case_seven_perfect_no (u v : V) (E : Vert ↪ V)
    (huv : u ≠ v) (heu : ∀ k, E k≠u) (hev : ∀ k, E k≠v)
    (h36 : Fintype.card V=36)
    (sym : ∀ a b, R a b ↔ R b a)
    (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (h8 : ∀ x, (Finset.univ.filter (R x)).card = 8)
    (hroots : ∀ k : Vert, (R (E k) u ↔ k.2=false) ∧ (R (E k) v ↔ k.2=true))
    (hblack : ∀ w, w≠u → w≠v → (∀ k, w≠E k) → ¬R w u ∧ ¬R w v)
    (hcap : ∀ x y, x≠y → ¬R x y →
      (Finset.univ.filter (fun z => R x z ∧ R y z)).card≤3)
    (edge : ∀ a b, R (E a) (E b) ↔ Adj (insert (none,none) matchingSix) a b) :
    False := by
  let e := endpoint7 E
  apply R39MatchingClosure.actual_seven_matching_no R u v e huv
    (fun k => heu _) (fun k => hev _) h36 sym irr tri h9 h8 (fun k => hroots _) _ _ _
  · intro w
    obtain ⟨hu,hv,hn⟩ := w.property
    exact hblack w.val hu hv ((endpoint7_cover E w.val).mp hn)
  · intro w a ha
    obtain ⟨hu,hv,hn⟩ := w.property
    have hb := hblack w.val hu hv ((endpoint7_cover E w.val).mp hn)
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact hcap _ _ hu.symm (fun h => hb.1 ((sym _ _).mp h))
    · exact hcap _ _ hv.symm (fun h => hb.2 ((sym _ _).mp h))
  · rintro ⟨i,b⟩ ⟨j,c⟩
    change R (E (slot7 i,b)) (E (slot7 j,c)) ↔ i=j ∧ b≠c
    rw [edge]
    cases b <;> cases c
    · simp [Adj]
    · change (true=true ∧ (slot7 i,slot7 j)∈insert (none,none) matchingSix) ↔ _
      rw [straight_none_none]
      simp [slot7.injective.eq_iff]
    · change (false=false ∧ (slot7 j,slot7 i)∈insert (none,none) matchingSix) ↔ _
      rw [straight_none_none]
      simp [slot7.injective.eq_iff,eq_comm]
    · simp [Adj]

#print axioms actual_case_six_pair_and_isolates_no
#print axioms actual_case_seven_perfect_no
end R39MuStraight
