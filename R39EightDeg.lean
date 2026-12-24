module
public import R39EightOverlap
public import R39LowDegrees
@[expose] public section


namespace R39EightDeg
open R39MuNames R39LowClassification R39MatchingActual R39EightCapacities
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem outer_exact_from_named_degree (u v : V) (E : Vert ↪ V)
    (C : Finset (Slot × Slot))
    (huv : u≠v) (heu : ∀ k, E k≠u) (hev : ∀ k, E k≠v)
    (hroots : ∀ k : Vert, (R (E k) u ↔ k.2=false) ∧ (R (E k) v ↔ k.2=true))
    (h8 : ∀ x, (Finset.univ.filter (R x)).card = 8)
    (sym : ∀ a b, R a b ↔ R b a)
    (edge : ∀ a b, R (E a) (E b) ↔ Adj C a b)
    (k : Vert) :
    (Finset.univ.filter (fun w : Outside u v (endpoint7 E) => R w.val (E k))).card +
      (Finset.univ.filter (Adj C k)).card = 7 := by
  classical
  let e := endpoint7 E
  let F : Fin 7 × Bool ≃ Vert := slot7.prodCongr (Equiv.refl Bool)
  obtain ⟨kk,hkk⟩ := F.surjective k
  have hEq (z : Fin 7 × Bool) : e z=E (F z) := rfl
  have h := R39LowDegrees.actual_endpoint_degree_split R u v e huv (fun _ => heu _) (fun _ => hev _)
    (fun z => hroots (F z)) h8 sym kk
  simp only [hEq,hkk] at h
  have H : (Finset.univ.filter (fun j : Fin 7 × Bool => R (E k) (E (F j)))).card =
      (Finset.univ.filter (Adj C k)).card := by
    have Z : (Finset.univ.filter (fun j : Fin 7 × Bool => R (E k) (E (F j)))).map F.toEmbedding =
        Finset.univ.filter (Adj C k) := by
      ext x
      constructor
      · intro hx
        obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(edge _ _).mp (Finset.mem_filter.mp hj).2⟩
      · intro hx
        obtain ⟨j,rfl⟩ := F.surjective x
        exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (edge _ _).mpr (Finset.mem_filter.mp hx).2⟩,rfl⟩
    simpa only [Finset.card_map] using congrArg Finset.card Z
  rwa [H] at h

#print axioms outer_exact_from_named_degree
end R39EightDeg
