module
public import R39P5Capacity
@[expose] public section


namespace R39P5End
open R39P56Tags R39P56Support
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_degree_saturated {r : V} (L : Finset V) (x : V)
    (h8 : (Finset.univ.filter (R r)).card=8)
    (hcard : L.card=8) (hall : ∀ y∈L, R r y) (hx : x∉L) :
    ¬R r x := by
  intro h
  have hIn : insert x L ⊆ Finset.univ.filter (R r) := by
    intro z hz
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,(Finset.mem_insert.mp hz).elim (fun e => e.symm ▸ h) (hall z)⟩
  have hC := Finset.card_le_card hIn
  rw [Finset.card_insert_of_notMem hx,h8,hcard] at hC
  omega

/-- For a leaf with a common red center, the red r—double hit is forced
by the actual four-point support deficit. The fifth black edge is the
real T-level black adjacency, not a missing H edge. -/
theorem actual_p5_endpoint_force_hit {P Z : Finset V} {beta : V}
    (S : Setup R P Z beta) (T : Finset V)
    (htblack : ∀ a∈T, ∀ b∈T, ¬R a b)
    (r t x y p q a : V)
    (hr : r∈Z) (ht : t∈Z) (hx : x∈Z) (hy : y∈Z)
    (htT : t∈T) (hxT : x∈T)
    (h4 : ({r,y,t,x} : Finset V).card=4)
    (hrt : ¬R r t)
    (tr : tag R P r={p}) (tt : tag R P t={q})
    (tx : tag R P x={p,a}) (ty : tag R P y={q,a}) :
    R r y := by
  refine actual_four_forced_by_five_black R S r y t x {p,q,a} h4 ?_
    (card_three_le p q a) hrt ?_ ?_ ?_ (htblack _ htT _ hxT)
  · intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact ⟨hr,by simp [tr,Finset.insert_subset_iff]⟩
    · exact ⟨hy,by simp [ty,Finset.insert_subset_iff]⟩
    · exact ⟨ht,by simp [tt,Finset.insert_subset_iff]⟩
    · exact ⟨hx,by simp [tx,Finset.insert_subset_iff]⟩
  · exact shared_tag_black R P r x p S.sym S.tri (by simp [tr]) (by simp [tx])
  · exact shared_tag_black R P y t q S.sym S.tri (by simp [ty]) (by simp [tt])
  · exact shared_tag_black R P y x a S.sym S.tri (by simp [ty]) (by simp [tx])

theorem actual_p5_end_saturation_contradiction {P Z : Finset V} {beta : V}
    (S : Setup R P Z beta) (T : Finset V)
    (htblack : ∀ a∈T, ∀ b∈T, ¬R a b)
    (r j x y p q a : V)
    (hr : r∈Z) (hj : j∈Z) (hx : x∈Z) (hy : y∈Z)
    (hjT : j∈T) (hxT : x∈T)
    (h4 : ({r,y,j,x} : Finset V).card=4)
    (tr : tag R P r={p}) (tj : tag R P j={q})
    (tx : tag R P x={p,a}) (ty : tag R P y={q,a})
    (L : Finset V) (h8 : (Finset.univ.filter (R r)).card=8)
    (hcard : L.card=8) (hall : ∀ z∈L, R r z) (hjOut : j∉L) (hyOut : y∉L) :
    False := by
  have hBlack := actual_degree_saturated R L j h8 hcard hall hjOut
  have hForce := actual_p5_endpoint_force_hit R S T htblack r j x y p q a hr hj hx hy hjT hxT
    h4 hBlack tr tj tx ty
  exact actual_degree_saturated R L y h8 hcard hall hyOut hForce

#print axioms actual_p5_endpoint_force_hit
#print axioms actual_p5_end_saturation_contradiction
end R39P5End
