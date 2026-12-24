module
public import R39FiveTop
@[expose] public section


namespace R39SelectedRoot
open R39StarTop R39P56Root R39P56Support R39LowClassification R39EightTwoExtras R39MuNames R39MuStraight R39StarSlot
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem right_isolate_to_capacity_root (u v z : V)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (huv : R u v) (hz : z∈side R v u)
    (hiso : ∀ x∈side R u v, ¬R x z) :
    u≠z ∧ ¬R u z ∧ R z v ∧
    (∀ x, R u x → R z x → x=v) ∧
    Setup R (side R u v) (resid R u z) z ∧
    block R u z v = (side R v u).erase z := by
  have hzu : z≠u := (Finset.mem_erase.mp hz).1
  have hvz : R v z := (Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).2
  have hzv := (sym _ _).mp hvz
  have huz : ¬R u z := fun H => tri _ _ _ huv hvz ((sym _ _).mp H)
  have uniq (x : V) (hx : R u x) (hm : R z x) : x=v := by
    by_contra H
    exact hiso x (Finset.mem_erase.mpr ⟨H,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩) ((sym _ _).mp hm)
  refine ⟨hzu.symm,huz,hzv,uniq,actual_single_root_setup R u z v sym irr tri h9 h8 huz huv hzv uniq,?_⟩
  ext x
  simp only [block,resid,side,Finset.mem_erase,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨hxu,hxz,_,_⟩,hvx⟩
    exact ⟨hxz,hxu,hvx⟩
  · rintro ⟨hxz,hxu,hvx⟩
    exact ⟨⟨hxu,hxz,fun H => tri _ _ _ huv hvx ((sym _ _).mp H),
      fun H => tri _ _ _ hzv hvx ((sym _ _).mp H)⟩,hvx⟩

theorem p4_no_isolate (a b : Slot × Slot) (h : TwoDescription a b .p4) :
    (∀ i : Slot, ∃ j, (i,j)∈M a b) ∧
    (∀ j : Slot, ∃ i, (i,j)∈M a b) := by
  have hL : ∃ j, (none,j)∈M a b := by
    rcases h with rfl|rfl|⟨k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ⟨none,by simp [M]⟩
    · exact ⟨none,by simp [M]⟩
    · exact ⟨some k,by simp [M]⟩
    · exact ⟨some k,by simp [M]⟩
  have hR : ∃ i, (i,none)∈M a b := by
    rcases h with rfl|rfl|⟨k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ⟨none,by simp [M]⟩
    · exact ⟨none,by simp [M]⟩
    · exact ⟨some k,by simp [M]⟩
    · exact ⟨some k,by simp [M]⟩
  constructor
  · intro i
    cases i with
    | none => exact hL
    | some i => exact ⟨some i,by simp [M,mem_matchingSix]⟩
  · intro i
    cases i with
    | none => exact hR
    | some i => exact ⟨some i,by simp [M,mem_matchingSix]⟩

theorem selected_actual_shape (u v : V)
    (h36 : Fintype.card V=36) (huv : R u v)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (hcap : ∀ x y, x≠y → ¬R x y →
      (Finset.univ.filter (fun z => R x z ∧ R y z)).card≤3)
    (hmu : (((side R u v ×ˢ side R v u).filter (fun k => R k.1 k.2))).card=8)
    (hiso : Isolate R u v) :
    ∃ E : Vert ↪ V,
      (∀ y, y∈side R u v ↔ ∃ i, E (i,false)=y) ∧
      (∀ y, y∈side R v u ↔ ∃ i, E (i,true)=y) ∧
      ∃ a b k, a≠b ∧ a∉matchingSix ∧ b∉matchingSix ∧ TwoDescription a b k ∧
        (k=.p5 ∨ k=.p6) ∧ ∀ x y, R (E x) (E y) ↔ Adj (M a b) x y := by
  obtain ⟨E,hA,hB,a,b,k,hab,ha,hb,hd,hk,he⟩ :=
    R39EightMaster.actual_eight_edge_only_three R u v h36 huv sym irr tri h9 h8 hcap hmu
  refine ⟨E,hA,hB,a,b,k,hab,ha,hb,hd,?_,he⟩
  rcases hk with rfl|hh
  · exfalso
    obtain ⟨L,C⟩ := p4_no_isolate a b hd
    rcases hiso with ⟨x,hx,hxN⟩|⟨y,hy,hyN⟩
    · obtain ⟨i,rfl⟩ := (hA x).mp hx
      obtain ⟨j,hj⟩ := L i
      apply hxN (E (j,true)) ((hB _).mpr ⟨j,rfl⟩)
      exact (he _ _).mpr (by simpa [Adj] using hj)
    · obtain ⟨j,rfl⟩ := (hB y).mp hy
      obtain ⟨i,hi⟩ := C j
      apply hyN (E (i,false)) ((hA _).mpr ⟨i,rfl⟩)
      exact (he _ _).mpr (by simpa [Adj] using hi)
  · exact hh

#print axioms right_isolate_to_capacity_root
#print axioms selected_actual_shape
end R39SelectedRoot
