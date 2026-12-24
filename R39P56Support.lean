module
public import R39P56Tags
@[expose] public section


namespace R39P56Support
open R39P56Tags
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

structure Setup (P Z : Finset V) (beta : V) : Prop where
  sym : ∀ a b, R a b ↔ R b a
  irr : ∀ a, ¬R a a
  tri : ∀ a b c, R a b → R b c → ¬R c a
  h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j)
  p7 : P.card=7
  pBlack : ∀ a∈P, ∀ b∈P, ¬R a b
  disj : Disjoint Z P
  betaP : beta∉P
  betaZ : beta∉Z
  betaBlack : ∀ a∈Z∪P, ¬R beta a

theorem actual_forces_deficit_edge {P Z : Finset V} {beta : V} (S : Setup R P Z beta)
    (F A : Finset V) (u v : V)
    (hFZ : F⊆Z)
    (hA : ∀ a∈F, tag R P a ⊆ A) (hsmall : A.card<F.card)
    (only : ∀ a∈F, ∀ b∈F, R a b → (a=u ∧ b=v) ∨ (a=v ∧ b=u)) :
    R u v := by
  by_contra h
  have hF : ∀ a∈F, ∀ b∈F, ¬R a b := by
    intro a ha b hb hr
    rcases only a ha b hb hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h hr
    · exact h ((S.sym _ _).mp hr)
  have hl := actual_label_union_ge R beta F P S.sym (S.irr _) S.h9 S.p7
    (S.disj.mono_left hFZ) (fun h => S.betaZ (hFZ h)) S.betaP hF S.pBlack
    (by intro a ha; exact S.betaBlack a (Finset.mem_union.mp ha |>.elim
      (fun h => Finset.mem_union_left _ (hFZ h)) (Finset.mem_union_right _)))
  have hsub : F.biUnion (tag R P) ⊆ A := by
    intro x hx
    obtain ⟨a,ha,hr⟩ := Finset.mem_biUnion.mp hx
    exact hA a ha hr
  exact (not_le_of_gt hsmall) (hl.trans (Finset.card_le_card hsub))

theorem actual_neighborhood_deficit {P Z : Finset V} {beta : V} (S : Setup R P Z beta)
    (F A : Finset V) (u : V)
    (hFZ : F⊆Z)
    (hA : ∀ a∈F, tag R P a ⊆ A) (hsmall : A.card<F.card)
    (hN : ∀ a∈F, R u a) : False := by
  have h := actual_forces_deficit_edge R S F A u u hFZ hA hsmall (by
    intro a ha b hb hr
    exact (S.tri _ _ _ (hN a ha) hr ((S.sym _ _).mp (hN b hb))).elim)
  exact S.irr u h

theorem actual_four_forced_by_five_black {P Z : Finset V} {beta : V} (S : Setup R P Z beta)
    (u v x y : V) (A : Finset V)
    (h4 : ({u,v,x,y} : Finset V).card=4)
    (hZA : ∀ a∈({u,v,x,y} : Finset V), a∈Z ∧ tag R P a⊆A)
    (hA : A.card≤3)
    (hux : ¬R u x) (huy : ¬R u y) (hvx : ¬R v x) (hvy : ¬R v y)
    (hxy : ¬R x y) : R u v := by
  apply actual_forces_deficit_edge R S {u,v,x,y} A u v
    (fun a ha => (hZA a ha).1) (fun a ha => (hZA a ha).2) (by omega)
  intro a ha b hb hr
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl
  all_goals first
    | exact Or.inl ⟨rfl,rfl⟩
    | exact Or.inr ⟨rfl,rfl⟩
    | exact (S.irr _ hr).elim
    | exact (hux hr).elim
    | exact (huy hr).elim
    | exact (hvx hr).elim
    | exact (hvy hr).elim
    | exact (hxy hr).elim
    | exact (hux ((S.sym _ _).mp hr)).elim
    | exact (huy ((S.sym _ _).mp hr)).elim
    | exact (hvx ((S.sym _ _).mp hr)).elim
    | exact (hvy ((S.sym _ _).mp hr)).elim
    | exact (hxy ((S.sym _ _).mp hr)).elim

#print axioms actual_forces_deficit_edge
#print axioms actual_neighborhood_deficit
#print axioms actual_four_forced_by_five_black
end R39P56Support
namespace R39P56Support
open R39P56Tags
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem card_three_le (p q a : V) : ({p,q,a} : Finset V).card≤3 := by
  have h := Finset.card_insert_le p ({q,a} : Finset V)
  have h' := Finset.card_insert_le q ({a} : Finset V)
  simp only [Finset.card_singleton] at h'
  omega

theorem actual_copy_support {P Z : Finset V} {beta : V} (S : Setup R P Z beta)
    (r d y z p q a : V)
    (hr : r∈Z) (hd : d∈Z) (hy : y∈Z) (hz : z∈Z)
    (h4 : ({r,z,d,y} : Finset V).card=4)
    (tr : tag R P r={p}) (td : tag R P d={p,q})
    (ty : tag R P y={a,p}) (tz : tag R P z={a,q}) :
    R r z := by
  refine actual_four_forced_by_five_black R S r z d y {p,q,a} h4 ?_
    (card_three_le p q a) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact ⟨hr,by simp [tr,Finset.insert_subset_iff]⟩
    · exact ⟨hz,by simp [tz,Finset.insert_subset_iff]⟩
    · exact ⟨hd,by simp [td,Finset.insert_subset_iff]⟩
    · exact ⟨hy,by simp [ty,Finset.insert_subset_iff]⟩
  · exact shared_tag_black R P r d p S.sym S.tri (by simp [tr,Finset.insert_subset_iff]) (by simp [td,Finset.insert_subset_iff])
  · exact shared_tag_black R P r y p S.sym S.tri (by simp [tr,Finset.insert_subset_iff]) (by simp [ty,Finset.insert_subset_iff])
  · exact shared_tag_black R P z d q S.sym S.tri (by simp [tz,Finset.insert_subset_iff]) (by simp [td,Finset.insert_subset_iff])
  · exact shared_tag_black R P z y a S.sym S.tri (by simp [tz,Finset.insert_subset_iff]) (by simp [ty,Finset.insert_subset_iff])
  · exact shared_tag_black R P d y p S.sym S.tri (by simp [td,Finset.insert_subset_iff]) (by simp [ty,Finset.insert_subset_iff])

/-- Two auxiliary neighbors of the same supported single would put the
two neighbors and their two copied double tags in one true red neighborhood. -/
theorem actual_support_at_most_one_neighbor {P Z : Finset V} {beta : V} (S : Setup R P Z beta)
    (r s t ds dt yr ys yt pr ps pt a : V)
    (hr : r∈Z) (hs : s∈Z) (ht : t∈Z) (hds : ds∈Z) (hdt : dt∈Z)
    (hyr : yr∈Z) (hys : ys∈Z) (hyt : yt∈Z)
    (h4s : ({r,ys,ds,yr} : Finset V).card=4)
    (h4t : ({r,yt,dt,yr} : Finset V).card=4)
    (h4 : ({s,t,ys,yt} : Finset V).card=4)
    (hrs : R r s) (hrt : R r t)
    (tr : tag R P r={pr}) (ts : tag R P s={ps}) (tt : tag R P t={pt})
    (tds : tag R P ds={pr,ps}) (tdt : tag R P dt={pr,pt})
    (tyr : tag R P yr={a,pr}) (tys : tag R P ys={a,ps}) (tyt : tag R P yt={a,pt}) :
    False := by
  have hrys := actual_copy_support R S r ds yr ys pr ps a hr hds hyr hys h4s tr tds tyr tys
  have hryt := actual_copy_support R S r dt yr yt pr pt a hr hdt hyr hyt h4t tr tdt tyr tyt
  exact actual_neighborhood_deficit R S {s,t,ys,yt} {ps,pt,a} r
    (by intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx;
        rcases hx with rfl|rfl|rfl|rfl; exact hs; exact ht; exact hys; exact hyt)
    (by intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx;
        rcases hx with rfl|rfl|rfl|rfl <;> simp [ts,tt,tys,tyt,Finset.insert_subset_iff])
    (by have h := card_three_le ps pt a; omega)
    (by intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx;
        rcases hx with rfl|rfl|rfl|rfl; exact hrs; exact hrt; exact hrys; exact hryt)

#print axioms actual_copy_support
#print axioms actual_support_at_most_one_neighbor
end R39P56Support
namespace R39P56Support
open R39P56Tags
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_missing_double_forces_support_red {P Z : Finset V} {beta : V} (S : Setup R P Z beta)
    (r w ya yb p a b : V)
    (hr : r∈Z) (hw : w∈Z) (ha : ya∈Z) (hb : yb∈Z)
    (h4 : ({r,w,ya,yb} : Finset V).card=4)
    (tr : tag R P r={p}) (tw : tag R P w={a,b})
    (ta : tag R P ya={a,p}) (tb : tag R P yb={b,p}) : R r w := by
  refine actual_four_forced_by_five_black R S r w ya yb {p,a,b} h4 ?_
    (card_three_le p a b) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact ⟨hr,by simp [tr,Finset.insert_subset_iff]⟩
    · exact ⟨hw,by simp [tw]⟩
    · exact ⟨ha,by simp [ta,Finset.insert_subset_iff]⟩
    · exact ⟨hb,by simp [tb,Finset.insert_subset_iff]⟩
  · exact shared_tag_black R P r ya p S.sym S.tri (by simp [tr,Finset.insert_subset_iff]) (by simp [ta,Finset.insert_subset_iff])
  · exact shared_tag_black R P r yb p S.sym S.tri (by simp [tr,Finset.insert_subset_iff]) (by simp [tb,Finset.insert_subset_iff])
  · exact shared_tag_black R P w ya a S.sym S.tri (by simp [tw]) (by simp [ta,Finset.insert_subset_iff])
  · exact shared_tag_black R P w yb b S.sym S.tri (by simp [tw]) (by simp [tb,Finset.insert_subset_iff])
  · exact shared_tag_black R P ya yb p S.sym S.tri (by simp [ta,Finset.insert_subset_iff]) (by simp [tb,Finset.insert_subset_iff])

theorem two_missing_doubles_no_shared_support {P Z : Finset V} {beta : V}
    (S : Setup R P Z beta) (u v ya yb a b p : V)
    (hu : u∈Z) (hv : v∈Z) (hy : ya∈Z) (hz : yb∈Z)
    (h4 : ({u,v,ya,yb} : Finset V).card=4)
    (tu : tag R P u={a,b}) (tv : tag R P v={a,b})
    (ty : tag R P ya={a,p}) (tz : tag R P yb={b,p}) :
    False := by
  have h := actual_four_forced_by_five_black R S u v ya yb {a,b,p} h4
    (by intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx;
        rcases hx with rfl|rfl|rfl|rfl;
        exact ⟨hu,by simp [tu]⟩; exact ⟨hv,by simp [tv]⟩;
        exact ⟨hy,by simp [ty,Finset.insert_subset_iff]⟩; exact ⟨hz,by simp [tz,Finset.insert_subset_iff]⟩)
    (card_three_le a b p)
    (shared_tag_black R P u ya a S.sym S.tri (by simp [tu]) (by simp [ty,Finset.insert_subset_iff]))
    (shared_tag_black R P u yb b S.sym S.tri (by simp [tu]) (by simp [tz,Finset.insert_subset_iff]))
    (shared_tag_black R P v ya a S.sym S.tri (by simp [tv]) (by simp [ty,Finset.insert_subset_iff]))
    (shared_tag_black R P v yb b S.sym S.tri (by simp [tv]) (by simp [tz,Finset.insert_subset_iff]))
    (shared_tag_black R P ya yb p S.sym S.tri (by simp [ty,Finset.insert_subset_iff]) (by simp [tz,Finset.insert_subset_iff]))
  exact (shared_tag_black R P u v a S.sym S.tri (by simp [tu]) (by simp [tv])) h

theorem common_aux_leaf_forces_cross_hit {P Z : Finset V} {beta : V} (S : Setup R P Z beta)
    (r s t dr ds p q a : V)
    (hr : r∈Z) (hs : s∈Z) (hdr : dr∈Z) (hds : ds∈Z)
    (h4 : ({r,ds,s,dr} : Finset V).card=4)
    (hrt : R r t) (hst : R s t)
    (tr : tag R P r={p}) (ts : tag R P s={q})
    (tdr : tag R P dr={p,a}) (tds : tag R P ds={q,a}) :
    R r ds ∨ R s dr := by
  by_cases hc : R s dr
  · exact Or.inr hc
  refine Or.inl (actual_four_forced_by_five_black R S r ds s dr {p,q,a} h4 ?_
    (card_three_le p q a) ?_ ?_ ?_ ?_ hc)
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact ⟨hr,by simp [tr,Finset.insert_subset_iff]⟩
    · exact ⟨hds,by simp [tds,Finset.insert_subset_iff]⟩
    · exact ⟨hs,by simp [ts,Finset.insert_subset_iff]⟩
    · exact ⟨hdr,by simp [tdr,Finset.insert_subset_iff]⟩
  · exact fun h => S.tri _ _ _ h hst ((S.sym _ _).mp hrt)
  · exact shared_tag_black R P r dr p S.sym S.tri (by simp [tr,Finset.insert_subset_iff]) (by simp [tdr,Finset.insert_subset_iff])
  · exact shared_tag_black R P ds s q S.sym S.tri (by simp [tds,Finset.insert_subset_iff]) (by simp [ts,Finset.insert_subset_iff])
  · exact shared_tag_black R P ds dr a S.sym S.tri (by simp [tds,Finset.insert_subset_iff]) (by simp [tdr,Finset.insert_subset_iff])

#print axioms actual_missing_double_forces_support_red
#print axioms two_missing_doubles_no_shared_support
#print axioms common_aux_leaf_forces_cross_hit
end R39P56Support
namespace R39P56Support
open R39P56Tags
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

/-- The three common auxiliary leaves are impossible on the same true graph:
two necessarily force a cross hit in the same direction, making a forbidden
four-point independent subset within that center's red neighborhood. -/
theorem actual_no_k23_auxiliary {P Z : Finset V} {beta : V} (S : Setup R P Z beta)
    (r s p q : V) (t dr ds a : Fin 3 → V)
    (hr : r∈Z) (hs : s∈Z) (ht : ∀ i, t i∈Z) (hdr : ∀ i, dr i∈Z) (hds : ∀ i, ds i∈Z)
    (h4a : ∀ i, ({r,ds i,s,dr i} : Finset V).card=4)
    (h4r : ∀ i j, i≠j → ({t i,t j,dr i,dr j} : Finset V).card=4)
    (h4s : ∀ i j, i≠j → ({t i,t j,ds i,ds j} : Finset V).card=4)
    (hrt : ∀ i, R r (t i)) (hst : ∀ i, R s (t i))
    (tr : tag R P r={p}) (ts : tag R P s={q})
    (tt : ∀ i, tag R P (t i)={a i})
    (tdr : ∀ i, tag R P (dr i)={p,a i}) (tds : ∀ i, tag R P (ds i)={q,a i}) :
    False := by
  let b (i : Fin 3) : Bool := if R r (ds i) then false else true
  have H : ∀ b : Fin 3 → Bool, ∃ i j, i≠j ∧ b i=b j := by decide
  obtain ⟨i,j,hij,he⟩ := H b
  have hit (k : Fin 3) := common_aux_leaf_forces_cross_hit R S r s (t k) (dr k) (ds k) p q (a k)
    hr hs (hdr k) (hds k) (h4a k) (hrt k) (hst k) tr ts (tdr k) (tds k)
  by_cases hi : R r (ds i)
  · have hj : R r (ds j) := by
      by_contra hn
      simp [b,hi,hn] at he
    refine actual_neighborhood_deficit R S {t i,t j,ds i,ds j} {q,a i,a j} r ?_ ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl
      · exact ht _
      · exact ht _
      · exact hds _
      · exact hds _
    · intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl <;> simp [tt,tds,Finset.insert_subset_iff]
    · have hc := card_three_le q (a i) (a j)
      have h := h4s i j hij
      omega
    · intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl
      · exact hrt _
      · exact hrt _
      · exact hi
      · exact hj
  · have hj : ¬R r (ds j) := by
      intro hn
      simp [b,hi,hn] at he
    have hi' := (hit i).resolve_left hi
    have hj' := (hit j).resolve_left hj
    refine actual_neighborhood_deficit R S {t i,t j,dr i,dr j} {p,a i,a j} s ?_ ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl
      · exact ht _
      · exact ht _
      · exact hdr _
      · exact hdr _
    · intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl <;> simp [tt,tdr,Finset.insert_subset_iff]
    · have hc := card_three_le p (a i) (a j)
      have h := h4r i j hij
      omega
    · intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl
      · exact hst _
      · exact hst _
      · exact hi'
      · exact hj'

#print axioms actual_no_k23_auxiliary
end R39P56Support
namespace R39P56Support
open R39P56Tags
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

def HasDouble (P Z : Finset V) (p q : V) : Prop :=
  ∃ z∈Z, tag R P z={p,q}

theorem actual_H_edge_red {P Z : Finset V} {beta : V} (S : Setup R P Z beta)
    (r s p q : V) (hr : r∈Z) (hs : s∈Z) (hpq : p≠q)
    (tr : tag R P r={p}) (ts : tag R P s={q})
    (edge : HasDouble R P Z p q) : R r s := by
  obtain ⟨d,hd,td⟩ := edge
  have hne : r≠s := by
    intro h
    subst s
    have H : ({p} : Finset V) = {q} := tr.symm.trans ts
    exact hpq (Finset.singleton_inj.mp H)
  have hnd (x t : V) (tx : tag R P x={t}) : x≠d := by
    intro h
    subst x
    have H := congrArg Finset.card (tx.symm.trans td)
    rw [Finset.card_singleton,Finset.card_pair hpq] at H
    omega
  have hbX (x : V) (hx : x∈Z) := S.betaBlack x (Finset.mem_union_left _ hx)
  exact actual_auxiliary_edge_red R beta r s d P p q S.sym S.irr S.tri S.h9 S.p7 S.pBlack
    (fun h => Finset.disjoint_left.mp S.disj hr h)
    (fun h => Finset.disjoint_left.mp S.disj hs h)
    (fun h => Finset.disjoint_left.mp S.disj hd h)
    hne (hnd r p tr) (hnd s q ts) S.betaP
    (fun h => S.betaZ (h.symm ▸ hr)) (fun h => S.betaZ (h.symm ▸ hs))
    (fun h => S.betaZ (h.symm ▸ hd))
    (fun x hx => S.betaBlack x (Finset.mem_union_right _ hx))
    ⟨hbX r hr,hbX s hs,hbX d hd⟩ tr ts td

#print axioms actual_H_edge_red
end R39P56Support
