module
public import R39EightMaster
public import R39Appendix
@[expose] public section


namespace R39P56Tags
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

def tag (P : Finset V) (z : V) := P.filter (R z)

theorem shared_tag_black (P : Finset V) (x y a : V)
    (sym : ∀ a b, R a b ↔ R b a) (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (hx : a∈tag R P x) (hy : a∈tag R P y) : ¬R x y := by
  intro h
  exact tri x y a h (Finset.mem_filter.mp hy).2 ((sym _ _).mp (Finset.mem_filter.mp hx).2)

theorem actual_three_two_deficit (beta x y z : V) (P : Finset V) (p q : V)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (hP : P.card=7)
    (hPblack : ∀ a∈P, ∀ b∈P, ¬R a b)
    (hxb : x∉P) (hyb : y∉P) (hzb : z∉P)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hbP : beta∉P) (hbx : beta≠x) (hby : beta≠y) (hbz : beta≠z)
    (hPb : ∀ a∈P, ¬R beta a)
    (hbl : ¬R beta x ∧ ¬R beta y ∧ ¬R beta z)
    (hxx : ¬R x y) (hzz : ¬R x z) (hyy : ¬R y z)
    (hTx : tag R P x ⊆ {p,q}) (hTy : tag R P y ⊆ {p,q}) (hTz : tag R P z ⊆ {p,q}) :
    False := by
  let F : Finset V := {x,y,z}
  have hd : Disjoint F P := by simp [F,hxb,hyb,hzb]
  have hbF : beta∉F := by simp [F,hbx,hby,hbz]
  have hf : ∀ a∈F, ∀ b∈F, ¬R a b := by
    intro a ha b hb
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl
    · exact irr _
    · exact hxx
    · exact hzz
    · exact fun h => hxx ((sym _ _).mp h)
    · exact irr _
    · exact hyy
    · exact fun h => hzz ((sym _ _).mp h)
    · exact fun h => hyy ((sym _ _).mp h)
    · exact irr _
  have hbeta : ∀ a∈F∪P, ¬R beta a := by
    intro a ha
    rcases Finset.mem_union.mp ha with h|h
    · simp only [F,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl
      · exact hbl.1
      · exact hbl.2.1
      · exact hbl.2.2
    · exact hPb a h
  have H := R39Appendix.actual_support_no_deficit R beta F P sym (irr _) h9 hP hd hbF hbP hf hPblack hbeta
  have hc : F.card=3 := by simp [F,Finset.card_insert_of_notMem,hxy,hxz,hyz]
  have hsub : (P.filter (fun y => ∃ x∈F, R y x))⊆{p,q} := by
    intro w hw
    obtain ⟨hw, a,ha,hr⟩ := Finset.mem_filter.mp hw
    have hh : w∈tag R P a := Finset.mem_filter.mpr ⟨hw,(sym _ _).mp hr⟩
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact hTx hh
    · exact hTy hh
    · exact hTz hh
  have H2 := Finset.card_le_card hsub
  have Hp : ({p,q} : Finset V).card≤2 := by by_cases h : p=q <;> simp [h]
  omega

theorem actual_auxiliary_edge_red (beta x y z : V) (P : Finset V) (p q : V)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (hP : P.card=7)
    (hPblack : ∀ a∈P, ∀ b∈P, ¬R a b)
    (hxb : x∉P) (hyb : y∉P) (hzb : z∉P)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hbP : beta∉P) (hbx : beta≠x) (hby : beta≠y) (hbz : beta≠z)
    (hPb : ∀ a∈P, ¬R beta a)
    (hbl : ¬R beta x ∧ ¬R beta y ∧ ¬R beta z)
    (hTx : tag R P x={p}) (hTy : tag R P y={q}) (hTz : tag R P z={p,q}) :
    R x y := by
  by_contra hxy'
  have hpx : p∈tag R P x := by simp [hTx]
  have hqY : q∈tag R P y := by simp [hTy]
  have hpZ : p∈tag R P z := by simp [hTz]
  have hqZ : q∈tag R P z := by simp [hTz]
  exact actual_three_two_deficit R beta x y z P p q sym irr h9 hP hPblack
    hxb hyb hzb hxy hxz hyz hbP hbx hby hbz hPb hbl hxy'
    (shared_tag_black R P x z p sym tri hpx hpZ)
    (shared_tag_black R P y z q sym tri hqY hqZ)
    (by simp [hTx]) (by simp [hTy]) (by simp [hTz])

#print axioms actual_three_two_deficit
#print axioms actual_auxiliary_edge_red
end R39P56Tags
namespace R39P56Tags
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_label_union_ge (beta : V) (F P : Finset V)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ¬R beta beta)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (hP : P.card=7) (hd : Disjoint F P) (hbF : beta∉F) (hbP : beta∉P)
    (hF : ∀ a∈F, ∀ b∈F, ¬R a b) (hPi : ∀ a∈P, ∀ b∈P, ¬R a b)
    (hb : ∀ a∈F∪P, ¬R beta a) :
    F.card ≤ (F.biUnion (tag R P)).card := by
  have h : F.biUnion (tag R P) = P.filter (fun y => ∃ x∈F, R y x) := by
    ext y
    constructor
    · intro h
      obtain ⟨x,hx,hxy⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hyP,hR⟩ := Finset.mem_filter.mp hxy
      exact Finset.mem_filter.mpr ⟨hyP,x,hx,(sym _ _).mp hR⟩
    · intro h
      obtain ⟨hyP,x,hx,hR⟩ := Finset.mem_filter.mp h
      exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨hyP,(sym _ _).mp hR⟩⟩
  rw [h]
  exact R39Appendix.actual_support_no_deficit R beta F P sym irr h9 hP hd hbF hbP hF hPi hb

theorem actual_support_double_unique (beta x y z : V) (P : Finset V) (p q : V)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (hP : P.card=7)
    (hPblack : ∀ a∈P, ∀ b∈P, ¬R a b)
    (hxb : x∉P) (hyb : y∉P) (hzb : z∉P)
    (hxy : x≠y) (hxz : x≠z)
    (hbP : beta∉P) (hbx : beta≠x) (hby : beta≠y) (hbz : beta≠z)
    (hPb : ∀ a∈P, ¬R beta a)
    (hbl : ¬R beta x ∧ ¬R beta y ∧ ¬R beta z)
    (hTx : tag R P x={p}) (hTy : tag R P y={p,q}) (hTz : tag R P z={p,q}) :
    y=z := by
  by_contra hyz
  have hpx : p∈tag R P x := by simp [hTx]
  have hpY : p∈tag R P y := by simp [hTy]
  have hpZ : p∈tag R P z := by simp [hTz]
  exact actual_three_two_deficit R beta x y z P p q sym irr h9 hP hPblack
    hxb hyb hzb hxy hxz hyz hbP hbx hby hbz hPb hbl
    (shared_tag_black R P x y p sym tri hpx hpY)
    (shared_tag_black R P x z p sym tri hpx hpZ)
    (shared_tag_black R P y z p sym tri hpY hpZ)
    (by simp [hTx]) (by simp [hTy]) (by simp [hTz])

#print axioms actual_label_union_ge
#print axioms actual_support_double_unique
end R39P56Tags
