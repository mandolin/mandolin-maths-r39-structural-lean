module
public import R39SelectedRoot
@[expose] public section


namespace R39SelectedRoot
open R39StarTop R39P56Root R39P56Tags R39BOneOverlap
open R39LowClassification R39MuNames
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

def leftEmbedding (E : Vert ↪ V) : Slot ↪ V :=
  ⟨fun i => E (i,false),fun i j h => congrArg Prod.fst (E.injective h)⟩

theorem capacity_tag_column (u v : V) (E : Vert ↪ V) (C : Finset (Slot×Slot))
    (sym : ∀ x y, R x y ↔ R y x)
    (hA : ∀ x, x∈side R u v ↔ ∃ i, E (i,false)=x)
    (edge : ∀ i j, R (E (i,false)) (E (j,true)) ↔ (i,j)∈C)
    (j : Slot) :
    tag R (left R u v) (E (j,true)) = (col C j).map (leftEmbedding E) := by
  ext x
  constructor
  · intro hx
    obtain ⟨hS,hR⟩ := Finset.mem_filter.mp hx
    obtain ⟨i,rfl⟩ := (hA x).mp hS
    exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(edge i j).mp ((sym _ _).mp hR)⟩,rfl⟩
  · intro hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_filter.mpr ⟨(hA _).mpr ⟨i,rfl⟩,(sym _ _).mp ((edge i j).mpr (Finset.mem_filter.mp hi).2)⟩

theorem block_eq_nonisolated_slot_image (u v : V) (E : Vert ↪ V)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (huv : R u v)
    (hB : ∀ x, x∈side R v u ↔ ∃ j, E (j,true)=x)
    (hiso : ∀ x∈side R u v, ¬R x (E (none,true))) :
    block R u (E (none,true)) v =
      Finset.univ.map (⟨fun j : Fin 6 => E (some j,true), fun a b h =>
        Option.some.inj (congrArg Prod.fst (E.injective h))⟩ : Fin 6 ↪ V) := by
  have hz := (hB _).mpr ⟨none,rfl⟩
  rw [(right_isolate_to_capacity_root R u v _ sym irr tri h9 h8 huv hz hiso).2.2.2.2.2]
  ext x
  constructor
  · intro H
    obtain ⟨j,rfl⟩ := (hB x).mp (Finset.mem_erase.mp H).2
    cases j with
    | none => exact ((Finset.mem_erase.mp H).1 rfl).elim
    | some j => exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
  · intro H
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp H
    have hn : E (some j,true)≠E (none,true) := by
      intro h
      have H : (some j : Slot)=none := congrArg Prod.fst (E.injective h)
      cases H
    exact Finset.mem_erase.mpr ⟨hn,(hB _).mpr ⟨some j,rfl⟩⟩

#print axioms capacity_tag_column
#print axioms block_eq_nonisolated_slot_image

theorem p6_ordered_slots (a b : Slot×Slot) (ha : a∉matchingSix) (hb : b∉matchingSix)
    (h : R39EightTwoExtras.TwoDescription a b .p6) :
    ∃ i j k : Fin 6, i≠j ∧ i≠k ∧ j≠k ∧
       (a=(some i,some j) ∧ b=(some j,some k) ∨ b=(some i,some j) ∧ a=(some j,some k)) := by
  rcases a with ⟨_ | i,_ | j⟩ <;> rcases b with ⟨_ | k,_ | l⟩
  all_goals try simp [R39EightTwoExtras.TwoDescription,R39EightTwoExtras.both] at h
  rcases h with ⟨he,hn⟩|⟨he,hn⟩
  · subst k
    exact ⟨i,j,l,by simpa [R39MuStraight.mem_matchingSix] using ha,hn,
      by simpa [R39MuStraight.mem_matchingSix] using hb,Or.inl ⟨rfl,rfl⟩⟩
  · subst l
    exact ⟨k,i,j,by simpa [R39MuStraight.mem_matchingSix] using hb,Ne.symm hn,
      by simpa [R39MuStraight.mem_matchingSix] using ha,Or.inr ⟨rfl,rfl⟩⟩

theorem p6_columns (i j k : Fin 6) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    let C := R39StarSlot.M (some i,some j) (some j,some k)
    col C none=∅ ∧
    col C (some j)={some i,some j} ∧ col C (some k)={some j,some k} ∧
    ∀ x : Fin 6, x≠j → x≠k → col C (some x)={some x} := by
  dsimp only
  simp only [col,R39StarSlot.M]
  refine ⟨?_,?_,?_,?_⟩
  · ext y
    simp [R39MuStraight.mem_matchingSix]
  · ext y
    cases y <;> simp [R39MuStraight.mem_matchingSix,hjk,Ne.symm hjk,or_comm]
  · ext y
    cases y <;> simp [R39MuStraight.mem_matchingSix,hjk,Ne.symm hjk,or_comm]
  · intro x hx hx'
    ext y
    cases y <;> simp [R39MuStraight.mem_matchingSix,hx,hx']

#print axioms p6_columns

end R39SelectedRoot

