module
public import R39FiveAdj
@[expose] public section


namespace R39FiveShapes
open R39Appendix

theorem five_chart_from_cert (R : Fin 5 → Fin 5 → Prop) [DecidableRel R]
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (hv : valid (encode (fun k => decide (R (edgeTag k).1 (edgeTag k).2))).val=true) :
    (∃ e : Fin 5 ↪ Fin 5, ∃ s : Shape5, ∀ i j, shapeRel s i j → R (e i) (e j)) ∨
    (∃ z : Fin 5, ∀ x : Fin 5, x≠z → R z x) := by
  let m := encode (fun k => decide (R (edgeTag k).1 (edgeTag k).2))
  let t := cert m.val
  let w := perm t.2
  have H := certificate m hv
  have hGood : (List.finRange 5).all (fun i => (List.finRange 5).all (fun j =>
      (i == j) || !(w i == w j))) = true ∧
      (template t.1).all (fun p => adj m.val (w p.1) (w p.2))=true := by
    simpa only [good,Bool.and_eq_true] using H
  have inj : Function.Injective w := by
    intro i j he
    have hi := List.all_eq_true.mp hGood.1 i (List.mem_finRange i)
    have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
    simpa [he] using hj
  let e : Fin 5 ↪ Fin 5 := ⟨w,inj⟩
  have hred (i j : Fin 5) (hm : (i,j)∈template t.1) : R (w i) (w j) :=
    (adj_encode sym irr _ _).mp (List.all_eq_true.mp hGood.2 (i,j) hm)
  have caseWork (s : Shape5) (h : template t.1=shapeEdges s) :
      ∃ e : Fin 5 ↪ Fin 5, ∀ i j, shapeRel s i j → R (e i) (e j) := by
    refine ⟨e,?_⟩
    intro i j hh
    rcases hh with hh|hh
    · exact hred i j (h.symm ▸ hh)
    · exact (sym _ _).mp (hred j i (h.symm ▸ hh))
  by_cases h0 : t.1=0
  · obtain ⟨q,hq⟩ := caseWork .p3k2 (by simp [template,h0])
    exact Or.inl ⟨q,.p3k2,hq⟩
  by_cases h1 : t.1=1
  · obtain ⟨q,hq⟩ := caseWork .p5 (by simp [template,h0,h1])
    exact Or.inl ⟨q,.p5,hq⟩
  by_cases h2 : t.1=2
  · obtain ⟨q,hq⟩ := caseWork .fork (by simp [template,h0,h1,h2])
    exact Or.inl ⟨q,.fork,hq⟩
  refine Or.inr ⟨w 0,?_⟩
  intro x hx
  have surj : Function.Surjective w := Finite.surjective_of_injective inj
  obtain ⟨i,rfl⟩ := surj x
  have hn : i≠0 := fun E => hx (congrArg w E)
  have hh : ∀ i : Fin 5, i≠0 → (0,i)∈([(0,1),(0,2),(0,3),(0,4)] : List (Fin 5 × Fin 5)) := by decide
  apply hred 0 i
  simpa [template,h0,h1,h2] using hh i hn

#print axioms five_chart_from_cert
end R39FiveShapes

