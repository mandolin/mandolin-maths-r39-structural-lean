module
public import R39EightCore
@[expose] public section


namespace R39EightBad
open R39MuNames R39LowClassification R39MuStraight R39EightCore R39EightCapacities
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_two_p3_slots_no (E : Vert ↪ V) (i j : Fin 6) (hij : i≠j)
    (W : Finset V) (wOut : ∀ w∈W, ∀ k, w≠E k)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (edge : ∀ a b, R (E a) (E b) ↔
      Adj (matchingSix∪{(none,some i),(some j,none)}) a b)
    (hh : (extRed R W (E (some i,true))).card=5)
    (hr : (extRed R W (E (some i,true)) ∩ extRed R W (E (none,true))).card≤2)
    (hs : (extRed R W (E (some i,true)) ∩ extRed R W (E (some j,true))).card≤2) :
    False := by
  let S : Finset Vert := {(none,false),(some i,false),(none,true),(some j,true)}
  let H : Finset (Fin 6) := {i,j}
  let J := avoidTwo i j hij
  let X : Finset (Slot × Slot) := {(none,some i),(some j,none)}
  have hHot : ∀ p∈X, hot H p.1 ∧ hot H p.2 := by
    intro p hp
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> simp [hot,H]
  have hc : S.card+4=8 := by simp [S,Finset.card_insert_of_notMem,Prod.mk.injEq]
  have hSH : ∀ a∈S, hot H a.1 := by
    intro a ha
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> simp [hot,H]
  have him : ∀ a∈S, ∀ b∈S, ¬Adj (matchingSix∪X) a b := by
    intro a ha b hb
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;>
      simp [Adj,X,Prod.mk.injEq,hij,Ne.symm hij]
  have cov := hot_core_cover R (matchingSix∪X) X E edge sym irr tri h9 H rfl hHot 4 J.val
    (fun k => by simpa [H] using J.property k) S W wOut hc hSH him
  refine two_p3_capacity R W (E (some i,true)) (E (none,false)) (E (some i,false))
    (E (none,true)) (E (some j,true)) sym tri ?_ ?_ hh hr hs ?_
  · exact (edge (some i,true) (none,false)).mpr (by simp [Adj,Prod.mk.injEq])
  · exact (edge (some i,true) (some i,false)).mpr (by simp [Adj,Prod.mk.injEq])
  · intro w hw
    obtain ⟨k,hk,hR⟩ := cov w hw
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl|rfl
    · exact Or.inl hR
    · exact Or.inr (Or.inl hR)
    · exact Or.inr (Or.inr (Or.inl hR))
    · exact Or.inr (Or.inr (Or.inr hR))

theorem actual_c4_slots_no (E : Vert ↪ V) (i j : Fin 6) (hij : i≠j)
    (W : Finset V) (wOut : ∀ w∈W, ∀ k, w≠E k)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (edge : ∀ a b, R (E a) (E b) ↔
      Adj (matchingSix∪{(some i,some j),(some j,some i)}) a b)
    (h20 : W.card=20)
    (hiso : ∀ b : Bool, (extRed R W (E (none,b))).card≤7) :
    False := by
  let l := E (none,false)
  let r := E (none,true)
  let H : Finset (Fin 6) := {i,j}
  let J := avoidTwo i j hij
  let X : Finset (Slot × Slot) := {(some i,some j),(some j,some i)}
  have hHot : ∀ p∈X, hot H p.1 ∧ hot H p.2 := by
    intro p hp
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> simp [hot,H]
  have force (t : Bool) (w : V) (hw : w∈W) :
      ∃ a∈({l,r,E (some i,t),E (some j,t)} : Finset V), R w a := by
    let S : Finset Vert := {(none,false),(none,true),(some i,t),(some j,t)}
    have hc : S.card+4=8 := by simp [S,Finset.card_insert_of_notMem,Prod.mk.injEq,hij]
    have hSH : ∀ a∈S, hot H a.1 := by
      intro a ha
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl|rfl|rfl <;> simp [hot,H]
    have hS : ∀ a∈S, ∀ b∈S, ¬Adj (matchingSix∪X) a b := by
      intro a ha b hb
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at ha hb
      rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;>
        cases t <;> simp [Adj,X,Prod.mk.injEq,hij,Ne.symm hij]
    obtain ⟨x,hx,hr⟩ := hot_core_cover R (matchingSix∪X) X E edge sym irr tri h9 H rfl hHot 4 J.val
      (fun k => by simpa [H] using J.property k) S W wOut hc hSH hS w hw
    refine ⟨E x,?_ ,hr⟩
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> simp [l,r]
  apply c4_two_isolate_capacity R W l r h20 (hiso false) (hiso true)
  apply R39EightGeometry.actual_c4_isolate_cover R W l r
    (E (some i,false)) (E (some i,true)) (E (some j,false)) (E (some j,true)) sym tri
  · exact (edge _ _).mpr (by simp [Adj])
  · exact (edge _ _).mpr (by simp [Adj])
  · exact (edge _ _).mpr (by simp [Adj])
  · exact (edge _ _).mpr (by simp [Adj])
  · exact force false
  · exact force true

#print axioms actual_two_p3_slots_no
#print axioms actual_c4_slots_no
end R39EightBad
namespace R39EightBad
open R39MuNames R39LowClassification R39MuStraight R39EightCore R39EightCapacities
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

set_option maxHeartbeats 1500000 in
theorem actual_p3p4_slots_no (E : Vert ↪ V) (i j k : Fin 6)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (W : Finset V) (wOut : ∀ w∈W, ∀ k, w≠E k)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (edge : ∀ a b, R (E a) (E b) ↔
      Adj (matchingSix∪{(none,some i),(some j,some k)}) a b)
    (hh : (extRed R W (E (some i,true))).card=5)
    (hr : (extRed R W (E (some i,true)) ∩ extRed R W (E (none,true))).card≤2)
    (hs : (extRed R W (E (some i,true)) ∩ extRed R W (E (some j,true))).card≤2) :
    False := by
  let H : Finset (Fin 6) := {i,j,k}
  let J := avoid H 3 (by simp [H,Finset.card_insert_of_notMem,hij,hik,hjk])
  let X : Finset (Slot × Slot) := {(none,some i),(some j,some k)}
  let l : Vert := (none,false)
  let q : Vert := (some i,false)
  let t : Vert := (none,true)
  let a : Vert := (some k,false)
  let b : Vert := (some k,true)
  let c : Vert := (some j,false)
  let d : Vert := (some j,true)
  have hHot : ∀ p∈X, hot H p.1 ∧ hot H p.2 := by
    intro p hp
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> simp [hot,H]
  have force (x y : Vert) (hxy : (x=a ∧ y=c) ∨ (x=a ∧ y=d) ∨ (x=b ∧ y=d))
      (w : V) (hw : w∈W) : ∃ z∈({l,q,t,x,y} : Finset Vert), R w (E z) := by
    let S : Finset Vert := {l,q,t,x,y}
    have hc : S.card+3=8 := by
      rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp [S,l,q,t,a,b,c,d,Finset.card_insert_of_notMem,Prod.mk.injEq,hij,hik,hjk,
          Ne.symm hij,Ne.symm hik,Ne.symm hjk]
    have hSH : ∀ z∈S, hot H z.1 := by
      intro z hz
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl
      · simp [l,hot,H]
      · simp [q,hot,H]
      · simp [t,hot,H]
      · rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [a,b,c,d,hot,H]
      · rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [a,b,c,d,hot,H]
    have hi : ∀ x∈S, ∀ y∈S, ¬Adj (matchingSix∪X) x y := by
      intro x' hx y' hy
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx hy
      rcases hx with rfl|rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl|rfl <;>
        rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp [Adj,X,l,q,t,a,b,c,d,Prod.mk.injEq,hij,hik,hjk,Ne.symm hij,Ne.symm hik,Ne.symm hjk]
    exact hot_core_cover R (matchingSix∪X) X E edge sym irr tri h9 H rfl hHot 3 J.val
      J.property S W wOut hc hSH hi w hw
  refine R39EightOverlap.actual_p3p4_short_capacity R W (E (some i,true))
    (E l) (E q) (E t) (E a) (E d) sym tri ?_ ?_ hh hr hs ?_
  · exact (edge (some i,true) l).mpr (by simp [Adj,l,Prod.mk.injEq])
  · exact (edge (some i,true) q).mpr (by simp [Adj,q,Prod.mk.injEq])
  · intro w hw
    by_cases h1 : R w (E l)
    · exact Or.inl h1
    by_cases h2 : R w (E q)
    · exact Or.inr (Or.inl h2)
    by_cases h3 : R w (E t)
    · exact Or.inr (Or.inr (Or.inl h3))
    suffices hh : R w (E a) ∧ R w (E d) from Or.inr (Or.inr (Or.inr hh))
    have hp (x y : Vert) (hh : (x=a ∧ y=c) ∨ (x=a ∧ y=d) ∨ (x=b ∧ y=d)) :
        R w (E x) ∨ R w (E y) := by
      obtain ⟨z,hz,hr⟩ := force x y hh w hw
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl
      · exact (h1 hr).elim
      · exact (h2 hr).elim
      · exact (h3 hr).elim
      · exact Or.inl hr
      · exact Or.inr hr
    have hab : R (E a) (E b) := (edge _ _).mpr (by simp [Adj,a,b])
    have hcd : R (E c) (E d) := (edge _ _).mpr (by simp [Adj,c,d])
    exact R39SmallShapes.path_four_hits_both_leaves
      (fun ha hb => tri _ _ _ ha hab ((sym _ _).mp hb))
      (fun hc hd => tri _ _ _ hc hcd ((sym _ _).mp hd))
      (hp a c (Or.inl ⟨rfl,rfl⟩)) (hp a d (Or.inr (Or.inl ⟨rfl,rfl⟩)))
      (hp b d (Or.inr (Or.inr ⟨rfl,rfl⟩)))

#print axioms actual_p3p4_slots_no
end R39EightBad
namespace R39EightBad
open R39MuNames R39LowClassification R39MuStraight R39EightCore R39EightCapacities
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

set_option maxHeartbeats 3000000 in
theorem actual_two_p4_slots_no (E : Vert ↪ V) (i j k n : Fin 6)
    (hij : i≠j) (hik : i≠k) (hin : i≠n) (hjk : j≠k) (hjn : j≠n) (hkn : k≠n)
    (W : Finset V) (wOut : ∀ w∈W, ∀ k, w≠E k)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (edge : ∀ a b, R (E a) (E b) ↔
      Adj (matchingSix∪{(some i,some j),(some k,some n)}) a b)
    (h20 : W.card=20) (hiso : ∀ t : Bool, (extRed R W (E (none,t))).card≤7)
    (hoverlap : (extRed R W (E (none,false)) ∩ extRed R W (E (none,true))).Nonempty)
    (hcap : ∀ x y, x≠y → ¬R x y →
      (Finset.univ.filter (fun z => R x z ∧ R y z)).card≤3) :
    False := by
  let H : Finset (Fin 6) := {i,j,k,n}
  have hH : H.card+2=6 := by simp [H,Finset.card_insert_of_notMem,hij,hik,hin,hjk,hjn,hkn]
  let J := avoid H 2 hH
  let X : Finset (Slot × Slot) := {(some i,some j),(some k,some n)}
  let l : Vert := (none,false)
  let r : Vert := (none,true)
  let a : Vert := (some j,false)
  let b : Vert := (some j,true)
  let c : Vert := (some i,false)
  let d : Vert := (some i,true)
  let e : Vert := (some n,false)
  let f : Vert := (some n,true)
  let g : Vert := (some k,false)
  let h : Vert := (some k,true)
  have hHot : ∀ p∈X, hot H p.1 ∧ hot H p.2 := by
    intro p hp
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> simp [hot,H]
  have force (x y z t : Vert)
      (hxy : (x=a ∧ y=c) ∨ (x=a ∧ y=d) ∨ (x=b ∧ y=d))
      (hzt : (z=e ∧ t=g) ∨ (z=e ∧ t=h) ∨ (z=f ∧ t=h))
      (w : V) (hw : w∈W) : ∃ s∈({E l,E r,E x,E y,E z,E t} : Finset V), R w s := by
    let S : Finset Vert := {l,r,x,y,z,t}
    have hc : S.card+2=8 := by
      rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        rcases hzt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp [S,l,r,a,b,c,d,e,f,g,h,Finset.card_insert_of_notMem,Prod.mk.injEq,
          hij,hik,hin,hjk,hjn,hkn,Ne.symm hij,Ne.symm hik,Ne.symm hin,Ne.symm hjk,Ne.symm hjn,Ne.symm hkn]
    have hSH : ∀ zz∈S, hot H zz.1 := by
      rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        rcases hzt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      all_goals intro zz hz
      all_goals simp only [S,Finset.mem_insert,Finset.mem_singleton] at hz
      all_goals rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [l,r,a,b,c,d,e,f,g,h,hot,H]
    have hi : ∀ x∈S, ∀ y∈S, ¬Adj (matchingSix∪X) x y := by
      intro x' hx y' hy
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx hy
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl|rfl|rfl <;>
        rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        rcases hzt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp [Adj,X,l,r,a,b,c,d,e,f,g,h,Prod.mk.injEq,
          hij,hik,hin,hjk,hjn,hkn,Ne.symm hij,Ne.symm hik,Ne.symm hin,Ne.symm hjk,Ne.symm hjn,Ne.symm hkn]
    obtain ⟨s,hs,hr⟩ := hot_core_cover R (matchingSix∪X) X E edge sym irr tri h9 H rfl hHot 2 J.val
      J.property S W wOut hc hSH hi w hw
    refine ⟨E s,?_ ,hr⟩
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  have hcap' (x y : Vert) (hn' : x≠y) (hb' : ¬Adj (matchingSix∪X) x y) :
      (extRed R W (E x) ∩ extRed R W (E y)).card≤3 := by
    apply (Finset.card_le_card ?_).trans (hcap _ _ (fun h => hn' (E.injective h)) (fun h => hb' ((edge x y).mp h)))
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (sym _ _).mp (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2,
      (sym _ _).mp (Finset.mem_filter.mp (Finset.mem_inter.mp hz).2).2⟩
  have h1 := hcap' a d (by simp [a,d,Prod.mk.injEq])
    (by simp [Adj,X,a,d,Prod.mk.injEq,hij,Ne.symm hij,hkn,hjn,hjk])
  have h2 := hcap' e h (by simp [e,h,Prod.mk.injEq])
    (by simp [Adj,X,e,h,Prod.mk.injEq,hkn,Ne.symm hkn,hik,hin,hjn,Ne.symm hin,Ne.symm hjk])
  apply two_p4_capacity R W (E l) (E r) (E a) (E d) (E e) (E h)
    h20 (hiso false) (hiso true) hoverlap h1 h2
  have hab : R (E a) (E b) := (edge _ _).mpr (by simp [Adj,a,b])
  have hcd : R (E c) (E d) := (edge _ _).mpr (by simp [Adj,c,d])
  have hef : R (E e) (E f) := (edge _ _).mpr (by simp [Adj,e,f])
  have hgh : R (E g) (E h) := (edge _ _).mpr (by simp [Adj,g,h])
  apply R39EightGeometry.actual_two_p4_path_cover R W (E l) (E r) (E a) (E b) (E c) (E d)
    (E e) (E f) (E g) (E h) sym tri hab hcd hef hgh
  intro x y z t hxy hzt
  rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases hzt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals apply force <;> simp [a,b,c,d,e,f,g,h]

#print axioms actual_two_p4_slots_no
end R39EightBad

