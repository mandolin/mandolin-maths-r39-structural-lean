module
public import R39MuStraight
@[expose] public section


namespace R39MuP4
open R39MuNames R39LowClassification R39MuStraight
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_case_p4_no (E : Vert ↪ V) (i j : Fin 6) (hij : i≠j)
    (edge : ∀ a b, R (E a) (E b) ↔ Adj (insert (some i,some j) matchingSix) a b)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (W : Finset V) (wOut : ∀ w∈W, ∀ k, w≠E k)
    (h20 : W.card=20)
    (hiso : ∀ b : Bool, (W.filter (fun w => R w (E (none,b)))).card≤7)
    (hcap : ∀ x y, x≠y → ¬R x y →
      (Finset.univ.filter (fun z => R x z ∧ R y z)).card≤3) :
    False := by
  classical
  let P := ({i,j} : Finset (Fin 6))
  let I := Finset.univ \ P
  have hI : I.card=4 := by
    simp [I,P,Finset.card_sdiff,Finset.card_pair,hij]
  have he : Fintype.card (Fin 4) ≤ Fintype.card {k : Fin 6 // k∈I} := by simp [hI]
  obtain ⟨F⟩ := Function.Embedding.nonempty_of_card_le he
  let J : Fin 4 ↪ Fin 6 := F.trans ⟨Subtype.val,Subtype.val_injective⟩
  have hx (k : Fin 4) : J k≠i ∧ J k≠j := by
    have hh := (Finset.mem_sdiff.mp (F k).property).2
    change J k ∉ P at hh
    simpa [P,not_or] using hh
  let e : Fin 4 × Bool ↪ V :=
    (⟨fun p => (some (J p.1),p.2), by
      intro a b h
      exact Prod.ext (J.injective (Option.some.inj (congrArg (fun p : Vert => p.1) h)))
        (congrArg (fun p : Vert => p.2) h)⟩ : Fin 4 × Bool ↪ Vert).trans E
  let l := E (none,false)
  let r := E (none,true)
  let a := E (some j,false)
  let b := E (some j,true)
  let c := E (some i,false)
  let d := E (some i,true)
  have hAB : R a b := (edge _ _).mpr (by simp [Adj,Finset.mem_insert])
  have hCD : R c d := (edge _ _).mpr (by simp [Adj,Finset.mem_insert])
  have hoff (k k' : Fin 4) (B C : Bool) (hne : k≠k') : ¬R (e (k,B)) (e (k',C)) := by
    change ¬R (E (some (J k),B)) (E (some (J k'),C))
    rw [edge]
    have hne' : J k≠J k' := fun h => hne (J.injective h)
    cases B <;> cases C <;> simp [Adj,Finset.mem_insert,Prod.mk.injEq,hne',Ne.symm hne',hx,
      Ne.symm (hx k).1,Ne.symm (hx k').1]
  have hm (k : Fin 4) : R (e (k,false)) (e (k,true)) := by
    change R (E (some (J k),false)) (E (some (J k),true))
    exact (edge _ _).mpr (by simp [Adj,Finset.mem_insert])
  have hwe (w : V) (hw : w∈W) (k : Fin 4) (B : Bool) : w≠e (k,B) := wOut _ hw _
  have cap : (W.filter (fun w => R w a ∧ R w d)).card≤3 := by
    have hne : a≠d := fun h => by
      have H := congrArg Prod.snd (E.injective h)
      cases H
    have hn : ¬R a d := by
      rw [edge]
      simp [Adj,Finset.mem_insert,Prod.mk.injEq,hij,Ne.symm hij]
    apply (Finset.card_le_card ?_).trans (hcap a d hne hn)
    intro z hz
    obtain ⟨_,hz1,hz2⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(sym _ _).mp hz1,(sym _ _).mp hz2⟩
  apply R39SmallShapes.actual_path_four_with_four_matches_no R sym irr tri h9 e W l r a b c d
    hAB hCD hoff hm hwe _ h20 (hiso false) (hiso true) cap
  intro S hS
  have Eeq (x y : Vert) : E x=E y ↔ x=y := E.injective.eq_iff
  rcases hS with rfl|rfl|rfl
  all_goals refine ⟨?_,?_,?_,?_,?_⟩
  all_goals try solve
    | simp [l,r,a,b,c,d,Eeq,Finset.card_pair,Finset.card_insert_of_notMem,Prod.mk.injEq,hij,Ne.symm hij]
    | apply Finset.disjoint_left.mpr
      intro w hw h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with hh|hh|hh|hh <;> exact wOut _ hw _ hh
    | intro x hx' y hy'
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx' hy'
      rcases hx' with rfl|rfl|rfl|rfl <;> rcases hy' with rfl|rfl|rfl|rfl <;>
        simp [l,r,a,b,c,d,edge,Adj,Finset.mem_insert,Prod.mk.injEq,hij,Ne.symm hij]
    | intro k B
      change E (some (J k),B)∉_
      cases B <;> simp [l,r,a,b,c,d,Eeq,Finset.mem_insert,Prod.mk.injEq,hx]
    | intro x hx' k B
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx'
      rcases hx' with rfl|rfl|rfl|rfl <;> cases B <;>
        change ¬R _ (E (some (J k),_)) <;>
        simp [l,r,a,b,c,d,edge,Adj,Finset.mem_insert,Prod.mk.injEq,hx,
          Ne.symm (hx k).1,Ne.symm (hx k).2]

#print axioms actual_case_p4_no
end R39MuP4
