module
public import R39P6QOneTwo
@[expose] public section


namespace R39SelectedRoot
open R39StarTop R39P56Root R39P56Tags R39P56Support R39P56Singleton R39RootBudget R39Skeleton R39CrossActual
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_p6_q2_X1_exact (u v : V) (P : ActualP6Capacity R u v)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a) (huv : R u v)
    (low : layerCard (actualLabel R u) 1≤3)
    (r s : V) (hr : r∈qSet R u P.z v) (hs : s∈qSet R u P.z v) (hn : r≠s) :
    singleLayer R u={P.z,r,s} := by
  classical
  have neqZ (x : V) (hx : x∈qSet R u P.z v) : x≠P.z :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.2.1
  have low' : (singleLayer R u).card≤3 := by
    rwa [standalone_single_layer R u sym]
  have H : (Finset.univ.filter (R u)).filter (R P.z)={v} := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨fun h => P.roots.2.2.2 _ h.1 h.2,by rintro rfl; exact ⟨huv,P.roots.2.2.1⟩⟩
  have hz : P.z∈singleLayer R u := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,P.roots.1.symm,P.roots.2.1,by simp [label,H]⟩
  have hSub (x : V) (hx : x∈qSet R u P.z v) : x∈singleLayer R u := by
    obtain ⟨hZ,hN,ht⟩ := Finset.mem_filter.mp hx
    have hh := (Finset.mem_filter.mp hZ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh.1,hh.2.2.1,?_⟩
    rw [label_split R u v x huv,ht,if_neg (fun gg => hN ((sym _ _).mp gg))]
  have sub : ({P.z,r,s} : Finset V) ⊆ singleLayer R u := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with hh|hh|hh <;> subst x
    · exact hz
    · exact hSub r hr
    · exact hSub s hs
  have hcard : ({P.z,r,s} : Finset V).card=3 := by
    simp [Finset.card_insert_of_notMem,(neqZ r hr).symm,(neqZ s hs).symm,hn]
  exact (Finset.eq_of_subset_of_card_le sub (by omega)).symm

#print axioms actual_p6_q2_X1_exact
end R39SelectedRoot

