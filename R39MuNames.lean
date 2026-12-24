module
public import R39MatchingActual
public import R39ActualSixIndex
public import R39LowClassification
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section


namespace R39MuNames
open R39ActualSixIndex
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (R : V → V → Prop) [DecidableRel R]
abbrev Vert := Slot × Bool

def sideTotal (f g : Slot ↪ V) (hd : ∀ i j, f i≠g j) : Vert ↪ V :=
  ⟨fun k => if k.2 then g k.1 else f k.1,by
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    cases b <;> cases c
    · exact Prod.ext (f.injective h) rfl
    · exact (hd i j h).elim
    · exact (hd j i h.symm).elim
    · exact Prod.ext (g.injective h) rfl⟩

noncomputable def slot7 : Fin 7 ≃ Slot :=
  ((Fintype.equivFin Slot).trans (finCongr (by simp [Slot]))).symm

noncomputable def endpoint7 (E : Vert ↪ V) : Fin 7 × Bool ↪ V :=
  ((slot7.toEmbedding).prodMap (Function.Embedding.refl Bool)).trans E

theorem endpoint7_cover (E : Vert ↪ V) (x : V) :
    (∀ i b, x ≠ endpoint7 E (i,b)) ↔ ∀ k, x ≠ E k := by
  constructor
  · intro h k
    obtain ⟨i,hi⟩ := slot7.surjective k.1
    have he : endpoint7 E (i,k.2)=E k := congrArg E (Prod.ext hi rfl)
    simpa only [he] using h i k.2
  · intro h i b
    exact h ((slot7 i),b)

def Adj (C : Finset (Slot × Slot)) (a b : Vert) : Prop :=
  if a.2 then b.2=false ∧ (b.1,a.1)∈C else b.2=true ∧ (a.1,b.1)∈C

instance (C : Finset (Slot × Slot)) : DecidableRel (Adj C) := by
  intro a b
  unfold Adj
  infer_instance

theorem actual_adj (f g : Slot ↪ V) (hd : ∀ i j, f i≠g j)
    (hF : ∀ i j, ¬R (f i) (f j)) (hG : ∀ i j, ¬R (g i) (g j))
    (sym : ∀ a b, R a b ↔ R b a)
    (a b : Vert) :
    R (sideTotal f g hd a) (sideTotal f g hd b) ↔
    Adj (Finset.univ.filter (fun p : Slot × Slot => R (f p.1) (g p.2))) a b := by
  rcases a with ⟨i,p⟩; rcases b with ⟨j,q⟩
  cases p <;> cases q
  · simp [sideTotal,Adj,hF]
  · simp [sideTotal,Adj]
  · simpa [sideTotal,Adj] using sym (g i) (f j)
  · simp [sideTotal,Adj,hG]

#print axioms endpoint7_cover
#print axioms actual_adj
end R39MuNames
