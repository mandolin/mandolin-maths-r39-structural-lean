module
public import R39MuNames
public import R39SmallShapes
@[expose] public section


namespace R39MuIndexedCore
open R39MuNames R39ActualSixIndex
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (R : V → V → Prop) [DecidableRel R]

theorem exclude_core (C : Finset (Slot × Slot)) (E : Vert ↪ V)
    (edge : ∀ a b, R (E a) (E b) ↔ Adj C a b)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (m : ℕ) (J : Fin m ↪ Fin 6) (S : Finset Vert) (W : Finset V)
    (wOut : ∀ w∈W, ∀ k, w≠E k)
    (h20 : W.card=20) (h8 : S.card+m=8)
    (hSJ : ∀ i b, (some (J i),b)∉S)
    (hS : ∀ a∈S, ∀ b∈S, ¬Adj C a b)
    (hCross : ∀ a∈S, ∀ i b, ¬Adj C a (some (J i),b))
    (hOff : ∀ i j b c, i≠j → ¬Adj C (some (J i),b) (some (J j),c))
    (hMate : ∀ i, Adj C (some (J i),false) (some (J i),true))
    (cap : Vert → ℕ)
    (hcap : ∀ a∈S, (W.filter (fun w => R w (E a))).card ≤ cap a)
    (hcapSum : (∑ a ∈ S, cap a)<20) : False := by
  classical
  let F : Fin m × Bool ↪ Vert := ⟨fun k => (some (J k.1),k.2), by
    intro a b h
    exact Prod.ext (J.injective (Option.some.inj (congrArg Prod.fst h))) (congrArg (fun p : Vert => p.2) h)⟩
  let e := F.trans E
  let T := S.map E
  let cap' : V → ℕ := fun a => if h : ∃ k, E k=a then cap (Classical.choose h) else 0
  have hcap' (a : Vert) : cap' (E a)=cap a := by
    have h : ∃ k, E k=E a := ⟨a,rfl⟩
    have he : Classical.choose h = a := E.injective (Classical.choose_spec h)
    change (if hh : ∃ k, E k = E a then cap (Classical.choose hh) else 0)=cap a
    rw [dif_pos h,he]
  have hi (x : V) (hx : x∈T) : ∃ a∈S, E a=x := Finset.mem_map.mp hx
  apply R39SmallShapes.actual_core_shape_no R sym irr tri h9 m e T W cap'
  · simpa [T] using h8
  · apply Finset.disjoint_left.mpr
    intro x hw hT
    obtain ⟨a,_,rfl⟩ := hi x hT
    exact wOut _ hw a rfl
  · exact fun w hw i b => wOut _ hw _
  · intro a ha b hb
    obtain ⟨aa,haa,hEqA⟩ := hi a ha
    obtain ⟨bb,hbb,hEqB⟩ := hi b hb
    subst a; subst b
    exact fun h => hS aa haa bb hbb ((edge _ _).mp h)
  · intro i b h
    obtain ⟨a,ha,he⟩ := hi _ h
    have h' : a=(some (J i),b) := E.injective he
    exact hSJ i b (h' ▸ ha)
  · exact fun i j b c hn h => hOff i j b c hn ((edge _ _).mp h)
  · exact fun i => (edge _ _).mpr (hMate i)
  · intro a ha i b hac
    obtain ⟨aa,haa,hEqA⟩ := hi a ha
    subst a
    exact hCross aa haa i b ((edge _ _).mp hac)
  · intro a ha
    obtain ⟨aa,haa,hEqA⟩ := hi a ha
    subst a
    rw [hcap']
    exact hcap aa haa
  · exact h20
  · simp only [T,Finset.sum_map,Function.Embedding.coeFn_mk,hcap']
    exact hcapSum

#print axioms exclude_core
end R39MuIndexedCore
