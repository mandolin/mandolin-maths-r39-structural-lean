module
public import R39CapacitySlotTag
public import R39LowRootP56
@[expose] public section


namespace R39SelectedRoot
open R39StarTop R39P56Support R39P56Root R39P56Tags R39BOneOverlap
open R39LowClassification R39EightTwoExtras R39MuNames R39StarSlot
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

structure ActualP6Capacity (u v : V) where
  E : Vert ↪ V
  i : Fin 6
  j : Fin 6
  k : Fin 6
  ids : i≠j ∧ i≠k ∧ j≠k
  z : V
  hz : z=E (none,true)
  roots : u≠z ∧ ¬R u z ∧ R z v ∧ (∀ x, R u x → R z x → x=v)
  setup : Setup R (side R u v) (resid R u z) z
  left : ∀ x, x∈side R u v ↔ ∃ s, E (s,false)=x
  T : ∀ x, x∈block R u z v ↔ ∃ s : Fin 6, E (some s,true)=x
  double1 : tag R (side R u v) (E (some j,true))={E (some i,false),E (some j,false)}
  double2 : tag R (side R u v) (E (some k,true))={E (some j,false),E (some k,false)}
  singles : ∀ s : Fin 6, s≠j → s≠k →
    tag R (side R u v) (E (some s,true))={E (some s,false)}

theorem actual_p6_capacity_input (u v : V)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (huv : R u v) (H : ActualKind R u v .p6) :
    Nonempty (ActualP6Capacity R u v) := by
  obtain ⟨E,hA,hB,a,b,_,ha,hb,hd,edge⟩ := H
  obtain ⟨i,j,k,hij,hik,hjk,H⟩ := p6_ordered_slots a b ha hb hd
  let C := M (some i,some j) (some j,some k)
  have cEq : M a b=C := by
    rcases H with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact congrArg (fun F : Finset (Slot×Slot) => matchingSix ∪ F) (Finset.pair_comm _ _)
  have ed (s t : Slot) : R (E (s,false)) (E (t,true)) ↔ (s,t)∈C := by
    rw [edge,cEq]
    simp [Adj]
  obtain ⟨iso,colj,colk,cols⟩ := p6_columns i j k hij hik hjk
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
  refine ⟨⟨E,i,j,k,⟨hij,hik,hjk⟩,z,rfl,⟨hn,huz,hzv,huq⟩,hsetup,hA,?_,?_,?_,?_⟩⟩
  · intro x
    rw [T]
    simp [Finset.mem_map] <;> rfl
  · rw [tagCol,colj]
    simp [leftEmbedding] <;> rfl
  · rw [tagCol,colk]
    simp [leftEmbedding] <;> rfl
  · intro x hx hx'
    rw [tagCol,cols x hx hx']
    rfl

#print axioms actual_p6_capacity_input
end R39SelectedRoot


