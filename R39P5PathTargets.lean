module
public import R39P5ActualLedger
public import R39P6Q2Wings
@[expose] public section

namespace R39DoubleLedger
open R39P56Tags R39P56Support R39P56Root R39P56Singleton R39SelectedRoot R39StarTop R39MuNames R39LowClassification
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

def p5PathLabels {u v : V} (C : ActualP5Capacity R u v) : Finset V :=
  {C.E (C.p,false),C.E (C.q,false),C.E (C.t,false)}

theorem actual_p5_path_slots_distinct {u v : V} (C : ActualP5Capacity R u v) :
    C.p≠C.q ∧ C.p≠C.t ∧ C.q≠C.t := by
  obtain ⟨hp,hq,ht⟩|⟨hp,hq,ht⟩ := C.path_slots <;> simp [hp,hq,ht,C.ij]

theorem actual_p5_path_labels_distinct {u v : V} (C : ActualP5Capacity R u v) :
    C.E (C.p,false)≠C.E (C.q,false) ∧ C.E (C.p,false)≠C.E (C.t,false) ∧
    C.E (C.q,false)≠C.E (C.t,false) := by
  obtain ⟨hpq,hpt,hqt⟩ := actual_p5_path_slots_distinct R C
  exact ⟨fun H => hpq (congrArg Prod.fst (C.E.injective H)),
    fun H => hpt (congrArg Prod.fst (C.E.injective H)),
    fun H => hqt (congrArg Prod.fst (C.E.injective H))⟩

theorem actual_p5_nonpath_T_single {u v : V} (C : ActualP5Capacity R u v)
    (a : V) (ha : a∈left R u v) (hn : a∉p5PathLabels R C) :
    ∃ x∈block R u C.z v, tag R (left R u v) x={a} := by
  obtain ⟨i,rfl⟩ := (C.left a).mp ha
  have hs : ¬(i=C.p ∨ i=C.q ∨ i=C.t) := by
    intro H
    apply hn
    rcases H with rfl|rfl|rfl <;> simp [p5PathLabels]
  cases i with
  | none =>
    obtain ⟨hp,hq,ht⟩|⟨hp,hq,ht⟩ := C.path_slots <;> simp [hp,hq,ht] at hs
  | some i =>
    have hi : i≠C.i := by
      intro e
      subst i
      obtain ⟨hp,hq,ht⟩|⟨hp,hq,ht⟩ := C.path_slots <;> simp [hp,hq,ht] at hs
    have hj : i≠C.j := by
      intro e
      subst i
      obtain ⟨hp,hq,ht⟩|⟨hp,hq,ht⟩ := C.path_slots <;> simp [hp,hq,ht] at hs
    exact ⟨C.E (some i,true),(C.T _).mpr ⟨i,rfl⟩,C.singles i hi hj⟩

theorem actual_p5_T_single_nonpath {u v : V} (C : ActualP5Capacity R u v)
    (x a : V) (hx : x∈block R u C.z v) (tx : tag R (left R u v) x={a}) :
    a∉p5PathLabels R C := by
  obtain ⟨i,rfl⟩ := (C.T x).mp hx
  obtain ⟨npq,_,nqt⟩ := actual_p5_path_labels_distinct R C
  change tag R (side R u v) (C.E (some i,true))={a} at tx
  have c : (tag R (side R u v) (C.E (some i,true))).card=1 := by rw [tx,Finset.card_singleton]
  have hi : i≠C.i := by
    intro h; subst i
    rw [C.double1,Finset.card_pair npq] at c
    omega
  have hj : i≠C.j := by
    intro h; subst i
    rw [C.double2,Finset.card_pair nqt] at c
    omega
  have H := Finset.singleton_inj.mp (tx.symm.trans (C.singles _ hi hj))
  subst a
  intro H
  simp only [p5PathLabels,Finset.mem_insert,Finset.mem_singleton] at H
  have Q : (some i : Slot)=C.p ∨ some i=C.q ∨ some i=C.t := H.imp
    (fun h => congrArg Prod.fst (C.E.injective h)) (Or.imp (fun h => congrArg Prod.fst (C.E.injective h))
      (fun h => congrArg Prod.fst (C.E.injective h)))
  obtain ⟨hp,hq,ht⟩|⟨hp,hq,ht⟩ := C.path_slots <;> simp [hp,hq,ht,hi,hj] at Q

theorem actual_p5_U_tag_in_path {u v : V} (C : ActualP5Capacity R u v)
    (x a : V) (hx : x∈qSet R u C.z v) (tx : tag R (left R u v) x={a}) :
    a∈p5PathLabels R C := by
  classical
  by_contra H
  have ha : a∈left R u v := (Finset.mem_filter.mp (show a∈tag R (left R u v) x by simp [tx])).1
  obtain ⟨y,hy,ty⟩ := actual_p5_nonpath_T_single R C a ha H
  have E := real_singleton_tag_injective R C.setup x y a (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 tx ty
  exact (Finset.mem_filter.mp hx).2.1 (E.symm ▸ (Finset.mem_filter.mp hy).2)

theorem actual_p5_missing_iff_path_not_U {u v : V} (C : ActualP5Capacity R u v) (a : V) :
    a∈left R u v \ targets R (left R u v) (resid R u C.z) ↔
      a∈p5PathLabels R C ∧ ¬∃ r∈qSet R u C.z v, tag R (left R u v) r={a} := by
  constructor
  · intro H
    obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp H
    refine ⟨?_,?_⟩
    · by_contra ha
      obtain ⟨y,hy,ty⟩ := actual_p5_nonpath_T_single R C a hp ha
      exact hn (Finset.mem_filter.mpr ⟨hp,y,(Finset.mem_filter.mp hy).1,ty⟩)
    · rintro ⟨r,hr,tr⟩
      exact hn (Finset.mem_filter.mpr ⟨hp,r,(Finset.mem_filter.mp hr).1,tr⟩)
  · rintro ⟨ha,hn⟩
    have hp : a∈left R u v := by
      simp only [p5PathLabels,Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl|rfl <;> exact (C.left _).mpr ⟨_,rfl⟩
    refine Finset.mem_sdiff.mpr ⟨hp,?_⟩
    rintro H
    obtain ⟨_,x,hxz,tx⟩ := Finset.mem_filter.mp H
    by_cases hv : R v x
    · exact actual_p5_T_single_nonpath R C x a (Finset.mem_filter.mpr ⟨hxz,hv⟩) tx ha
    · exact hn ⟨x,Finset.mem_filter.mpr ⟨hxz,hv,by simp [tx]⟩,tx⟩

#print axioms actual_p5_missing_iff_path_not_U
end R39DoubleLedger

