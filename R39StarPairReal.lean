module
public import R39StarPairSlots
@[expose] public section


namespace R39StarSlot
open R39LowClassification R39EightTwoExtras R39MuStraight R39MuNames
variable {V : Type*} [DecidableEq V]

theorem real_p4_partner (R : V → V → Prop) [DecidableRel R]
    (E : Vert ↪ V) (a b : Slot × Slot) (A B : Finset V)
    (hA : ∀ x, x∈A ↔ ∃ i, E (i,false)=x)
    (hB : ∀ x, x∈B ↔ ∃ j, E (j,true)=x)
    (hedge : ∀ i j, R (E (i,false)) (E (j,true)) ↔ (i,j)∈M a b)
    (ha : a∉matchingSix) (hb : b∉matchingSix) (h : TwoDescription a b .p4)
    (hL : ∃ y, (none,y)∈M a b) (hR : ∃ x, (x,none)∈M a b)
    (p q z : V) (hp : p∈A) (hq : q∈A) (hz : z∈B) (hn : p≠q)
    (hpz : R p z) (hqz : R q z) :
    ∃ d x, (d=p ∨ d=q) ∧ x∈B ∧ x≠z ∧ R d x ∧
      ∀ e y, e∈A → y∈B → e≠d → R e z → R e y → y=z := by
  obtain ⟨i,rfl⟩ := (hA p).mp hp
  obtain ⟨j,rfl⟩ := (hA q).mp hq
  obtain ⟨k,rfl⟩ := (hB z).mp hz
  have hij : i≠j := fun h => hn (congrArg (fun t : Slot => E (t,false)) h)
  obtain ⟨d,x,hd,hx,hdx,hu⟩ := p4_adjacent_double a b ha hb h hL hR i j k hij
    ((hedge i k).mp hpz) ((hedge j k).mp hqz)
  refine ⟨E (d,false),E (x,true),hd.imp (congrArg (fun t : Slot => E (t,false))) (congrArg (fun t : Slot => E (t,false))),
    (hB _).mpr ⟨x,rfl⟩,fun g => hx (congrArg Prod.fst (E.injective g)),(hedge d x).mpr hdx,?_⟩
  intro e y he hy hn hd1 hd2
  obtain ⟨l,rfl⟩ := (hA e).mp he
  obtain ⟨w,rfl⟩ := (hB y).mp hy
  exact congrArg (fun t : Slot => E (t,true))
    (hu l w (fun h => hn (congrArg (fun t : Slot => E (t,false)) h)) ((hedge l k).mp hd1) ((hedge l w).mp hd2))

#print axioms real_p4_partner
end R39StarSlot

