module
public import R39P6CapacityParts
public import R39P56Bind
@[expose] public section


open scoped BigOperators
namespace R39DoubleLedger
open R39P56Root R39P56Support R39P56Singleton R39P56Tags R39P56Bind R39SelectedRoot
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem support_inter_T_bound
    (u z v r a b p w : V)
    (S : Setup R (left R u v) (resid R u z) z)
    (hT : ∀ x∈block R u z v, ∀ y∈block R u z v, ¬R x y)
    (hq : qSet R u z v={r}) (tr : tag R (left R u v) r={p})
    (hab : a≠b) (ha : a∉targets R (left R u v) (resid R u z))
    (hb : b∉targets R (left R u v) (resid R u z))
    (hwT : w∈block R u z v) (tw : tag R (left R u v) w={a,b}) :
    (supportSet R (left R u v) (resid R u z) a ∩
      supportSet R (left R u v) (resid R u z) b) ⊆ {p} := by
  classical
  intro c hc
  obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hc
  obtain ⟨hKnown,ha'⟩ := Finset.mem_filter.mp h1
  have hb' := (Finset.mem_filter.mp h2).2
  obtain ⟨_,x,hx,tx⟩ := Finset.mem_filter.mp hKnown
  have hx1 : (tag R (left R u v) x).card=1 := by simp [tx]
  by_cases hxt : x∈block R u z v
  · exfalso
    exact T_missing_double_support_disjoint R S _ hT x w c a b hx
      (Finset.mem_filter.mp hwT).1 hxt hwT
      (fun h => ha (h ▸ hKnown)) (fun h => hb (h ▸ hKnown)) hab tx tw ⟨ha',hb'⟩
  · have H : x∈qSet R u z v := Finset.mem_filter.mpr ⟨hx,
      fun h => hxt (Finset.mem_filter.mpr ⟨hx,h⟩),hx1⟩
    rw [hq] at H
    have xR := Finset.mem_singleton.mp H
    subst x
    exact Finset.mem_singleton.mpr (Finset.singleton_inj.mp (tx.symm.trans tr))

theorem missing_tag_fixed_of_pair {P Z : Finset V}
    (a b : V) (hab : a≠b) (M : P \ targets R P Z={a,b})
    (x : V) (hx : x∈missingDoubles R P Z) :
    tag R P x={a,b} := by
  classical
  have hsub : tag R P x ⊆ P \ targets R P Z := by
    intro p hp
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hp).1,
      fun H => (Finset.mem_filter.mp hx).2 ⟨p,H,hp⟩⟩
  rw [M] at hsub
  exact Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_pair hab,(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2])

theorem missing_pair_twice_support_disjoint {P Z : Finset V} {beta : V}
    (S : Setup R P Z beta) (a b : V) (hab : a≠b)
    (M : P \ targets R P Z={a,b}) (hW : (missingDoubles R P Z).card=2) :
    Disjoint (supportSet R P Z a) (supportSet R P Z b) := by
  classical
  apply Finset.disjoint_left.mpr
  intro p hpa hpb
  obtain ⟨hp,⟨y,hy,ty⟩⟩ := Finset.mem_filter.mp hpa
  obtain ⟨_,⟨z,hz,tz⟩⟩ := Finset.mem_filter.mp hpb
  obtain ⟨u,v,hn,H⟩ := Finset.card_eq_two.mp hW
  have hu : u∈missingDoubles R P Z := by rw [H]; simp
  have hv : v∈missingDoubles R P Z := by rw [H]; simp
  have tu := missing_tag_fixed_of_pair R a b hab M u hu
  have tv := missing_tag_fixed_of_pair R a b hab M v hv
  have ha : a∉targets R P Z := by
    have H : a∈P \ targets R P Z := by rw [M]; simp
    exact (Finset.mem_sdiff.mp H).2
  have hb : b∉targets R P Z := by
    have H : b∈P \ targets R P Z := by rw [M]; simp
    exact (Finset.mem_sdiff.mp H).2
  have hpa' : p≠a := fun hh => ha (hh ▸ hp)
  have hpb' : p≠b := fun hh => hb (hh ▸ hp)
  have diffMissing (w X : V)
      (tw : tag R P w={a,b}) (tX : p∈tag R P X) : w≠X := by
    intro he
    subst X
    simpa [tw,hpa',hpb'] using tX
  have dY : p∈tag R P y := by simp [ty]
  have dZ : p∈tag R P z := by simp [tz]
  have dyz : y≠z := by
    intro he
    subst z
    have H : a∈tag R P y := by simp [ty]
    simpa [tz,hab,hpa'.symm] using H
  have h4 : ({u,v,y,z}:Finset V).card=4 := by
    simp [Finset.card_insert_of_notMem,hn,diffMissing u y tu dY,diffMissing u z tu dZ,
      diffMissing v y tv dY,diffMissing v z tv dZ,dyz]
  exact two_missing_doubles_no_shared_support R S u v y z a b p
    (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
    (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1 hy hz h4 tu tv ty tz

#print axioms support_inter_T_bound
#print axioms missing_pair_twice_support_disjoint
end R39DoubleLedger
