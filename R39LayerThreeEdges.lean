module
public import R39LayerThree
public import R39P56RootEntry
@[expose] public section


open scoped BigOperators
namespace R39LayerThree
open R39RootBudget
variable {W : Type} [Fintype W] [LinearOrder W]
variable (E : W → W → Prop) [DecidableRel E] (l : W → ℕ)

theorem incid_self_twice (k : ℕ) (sym : ∀ x y, E x y ↔ E y x) (irr : ∀ x, ¬E x x) :
    incid E l k k=2*R39P56RootEntry.edgeCount E (layer l k) := by
  have h := R39P56RootEntry.edges_twice E (layer l k) sym irr
  rw [←h]
  apply Finset.sum_congr rfl
  intro x hx
  apply congrArg Finset.card
  unfold layer
  ext y
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun h => ⟨h.2,(sym _ _).mp h.1⟩,fun h => ⟨(sym _ _).mp h.2,h.1⟩⟩

theorem three_vertices_edges_le_two (S : Finset W) (hs : S.card=3)
    (sym : ∀ x y, E x y ↔ E y x) (irr : ∀ x, ¬E x x)
    (tri : ∀ x y z, E x y → E y z → ¬E z x) :
    R39P56Rows.paired E S S≤4 := by
  classical
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<S.card from by omega)
  have hh := Finset.card_erase_add_one hx
  obtain ⟨y,z,hyz,hyzS⟩ := Finset.card_eq_two.mp (show (S.erase x).card=2 by omega)
  have hy : y∈S.erase x := by rw [hyzS]; simp
  have hz : z∈S.erase x := by rw [hyzS]; simp
  have hxy : x≠y := (Finset.mem_erase.mp hy).1.symm
  have hxz : x≠z := (Finset.mem_erase.mp hz).1.symm
  have hS : S={x,y,z} := by rw [←Finset.insert_erase hx,hyzS]
  rw [hS]
  unfold R39P56Rows.paired
  have h1 : x∉({y,z} : Finset W) := by simp [hxy,hxz]
  have h2 : y∉({z} : Finset W) := by simp [hyz]
  simp only [Finset.sum_insert h1,Finset.sum_insert h2,Finset.sum_singleton]
  by_cases a : E x y <;> by_cases b : E x z <;> by_cases c : E y z
  all_goals
    have ar : E y x ↔ E x y := sym _ _
    have br : E z x ↔ E x z := sym _ _
    have cr : E z y ↔ E y z := sym _ _
    first
    | exact False.elim (tri x y z a c (br.mpr b))
    | simp [Finset.filter_insert,Finset.filter_singleton,a,b,c,ar,br,cr,irr,hxy,hxz,hyz]

theorem actual_layer_three_edge_options
    (sym : ∀ x y, E x y ↔ E y x) (irr : ∀ x, ¬E x x)
    (tri : ∀ x y z, E x y → E y z → ¬E z x)
    (h27 : Fintype.card W=27) (h56 : (∑ x, l x)=56)
    (degree : ∀ x : W, (Finset.univ.filter (fun y : W => E y x)).card+l x=8)
    (h1 : layerCard l 1=3) (h3 : layerCard l 3=5)
    (rows : ∀ x, layerEdges E l 1 x+l x≤layerEdges E l 3 x+2) :
    R39P56RootEntry.edgeCount E (layer l 3)=3 ∨
      R39P56RootEntry.edgeCount E (layer l 3)=4 := by
  have h11 : incid E l 1 1≤4 := by
    rw [incid_self_twice E l 1 sym irr,←R39P56RootEntry.edges_twice E _ sym irr]
    exact three_vertices_edges_le_two E _ h1 sym irr tri
  have epsn (x : W) : 0≤eps E l x := by
    unfold eps
    have h := rows x
    omega
  have up := e33_directed_le_of_eps E l sym h1 h3 epsn
    (eps_total_at_three E l sym h27 h56 degree h1 h3) h11
  have low : 5≤incid E l 3 3 := by
    have H : (∑ _x∈ layer l 3, (1:ℕ))≤ ∑ x∈layer l 3, layerEdges E l 3 x :=
      Finset.sum_le_sum (fun x hx => by have h := rows x; have hx' := (Finset.mem_filter.mp hx).2; omega)
    simp only [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at H
    change layerCard l 3≤incid E l 3 3 at H
    omega
  rw [incid_self_twice E l 3 sym irr] at up low
  omega

#print axioms actual_layer_three_edge_options
end R39LayerThree

