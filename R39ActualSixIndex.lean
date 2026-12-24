module
public import R39MatchingActual
public import Mathlib.Data.Finset.Prod
@[expose] public section


namespace R39ActualSixIndex
variable {V : Type*} [DecidableEq V]
variable (R : V → V → Prop) [DecidableRel R]
abbrev Slot := Option (Fin 6)

def indexSide (m : Fin 6 ↪ V) (x : V) (hx : ∀ i, m i≠x) : Slot ↪ V :=
  ⟨fun o => o.elim x m, by
    intro p q h
    cases p <;> cases q
    · rfl
    · exact (hx _ h.symm).elim
    · exact (hx _ h).elim
    · exact congrArg some (m.injective h)⟩

theorem indexed_exact_edges
    (A B : Finset V) (f g : Slot ↪ V)
    (hf : ∀ x, x∈A ↔ ∃ i, f i=x) (hg : ∀ x, x∈B ↔ ∃ i, g i=x) :
    ((Finset.univ.filter (fun k : Slot × Slot => R (f k.1) (g k.2))).map
      (f.prodMap g)) = (A ×ˢ B).filter (fun k => R k.1 k.2) := by
  classical
  ext ⟨x,y⟩
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,hij,he⟩ := Finset.mem_map.mp h
    have h1 : f i = x := congrArg Prod.fst he
    have h2 : g j = y := congrArg Prod.snd he
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(hf _).mpr ⟨i,h1⟩,(hg _).mpr ⟨j,h2⟩⟩,h1 ▸ h2 ▸ (Finset.mem_filter.mp hij).2⟩
  · intro h
    obtain ⟨hA,hB⟩ := Finset.mem_product.mp (Finset.mem_filter.mp h).1
    obtain ⟨i,hi⟩ := (hf _).mp hA
    obtain ⟨j,hj⟩ := (hg _).mp hB
    exact Finset.mem_map.mpr ⟨(i,j),Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hi.symm ▸ hj.symm ▸ (Finset.mem_filter.mp h).2⟩,
      Prod.ext hi hj⟩

theorem indexed_side_exact (A : Finset V) (f : Fin 6 ↪ V) (x : V)
    (hx : ∀ i, f i≠x) (hA : A=insert x (Finset.univ.map f)) :
    ∀ y, y∈A ↔ ∃ i, indexSide f x hx i=y := by
  intro y
  constructor
  · intro h
    rw [hA] at h
    obtain he|hm := Finset.mem_insert.mp h
    · exact ⟨none,he.symm⟩
    · obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hm
      exact ⟨some i,hi⟩
  · rintro ⟨i,rfl⟩
    rw [hA]
    cases i
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩)

#print axioms indexed_exact_edges
#print axioms indexed_side_exact
end R39ActualSixIndex
