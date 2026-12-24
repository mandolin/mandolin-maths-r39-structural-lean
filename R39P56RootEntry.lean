module
public import R39P56Rows
public import R39P56Bind
@[expose] public section

namespace R39P56RootEntry
open R39P56Root R39P56Rows R39P56Tags R39P56Support
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

def edgeCount (A : Finset V) : ℕ := ∑ x∈A,∑ y∈A, if x<y ∧ R x y then 1 else 0

theorem edges_twice (A : Finset V) (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a) :
    paired R A A=2*edgeCount R A := by
  let f := fun x y : V => if x<y ∧ R x y then (1:ℕ) else 0
  have h (x y : V) : (if R x y then (1:ℕ) else 0)=f x y+f y x := by
    rcases lt_trichotomy x y with hlt|he|hgt
    · simp [f,hlt,not_lt_of_ge hlt.le]
    · subst y; simp [f,irr]
    · simp [f,hgt,not_lt_of_ge hgt.le,←sym x y]
  simp only [paired,Finset.card_filter,h,Finset.sum_add_distrib]
  change (∑ x∈A,∑ y∈A,f x y)+(∑ x∈A,∑ y∈A,f y x)=2*_
  rw [Finset.sum_comm (f := fun x y => f y x)]
  change (∑ x∈A,∑ y∈A,f x y)+(∑ x∈A,∑ y∈A,f x y)=2*(∑ x∈A,∑ y∈A,f x y)
  omega

/-- The generic q=0 exclusion, now using the exact common black domain,
actual 19-point edge count and the true four-single layer. -/
theorem actual_root_q0_no (u v c : V)
    (hne : u≠v) (hab : ¬R u v)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h36 : Fintype.card V=36) (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (hUC : R u c) (hVC : R v c)
    (uniq : ∀ x, R u x → R v x → x=c)
    (hcap : ∀ x y, x≠y → ¬R x y → (Finset.univ.filter (fun z => R x z ∧ R y z)).card≤3)
    (h37 : 37≤edgeCount R (resid R u v))
    (animal : Fin 4 ↪ V) (p : Fin 4 → V) (a : Fin 3 ↪ V)
    (hT : ∀ i, animal i∈block R u v c)
    (hTag : ∀ i, tag R (left R u c) (animal i)={p i})
    (hAllSingles : ∀ z∈resid R u v, (tag R (left R u c) z).card=1 → ∃ i, animal i=z)
    (hdisj : ∀ i j, p i≠a j)
    (hP : ∀ x∈left R u c, (∃ i, p i=x) ∨ ∃ j, a j=x)
    (w : V) (hwT : w∈block R u v c)
    (tw : tag R (left R u c) w={a 0,a 1}) : False := by
  classical
  let P := left R u c
  let Z := resid R u v
  let T := block R u v c
  let m := edgeCount R Z
  have hm := edges_twice R Z sym irr
  have hX : Z.filter (fun z => (tag R P z).card=1) = Finset.univ.map animal := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi⟩ := hAllSingles z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2
      exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩
    · intro hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hT i)).1,by simp [P,hTag]⟩
  have hS := actual_single_root_setup R u v c sym irr tri h9 h8 hab hUC hVC uniq
  have hTB := (actual_single_root_T_exact R u v c hne sym tri h8 hUC hVC).2
  have DD := actual_double_inventory_eq R u v c hne hab sym irr tri h36 h8 h9 hUC hVC uniq hcap
    m 0 hm (by simp [P,Z,hX])
  rw [Nat.mul_zero,Nat.sub_zero] at DD
  exact R39P56Bind.actual_zero_single_no R hS T hTB animal p a
    (fun i => (Finset.mem_filter.mp (hT i)).1) hT hTag hdisj hP
    w (Finset.mem_filter.mp hwT).1 hwT tw m h37 DD

#print axioms edges_twice
#print axioms actual_root_q0_no
end R39P56RootEntry
