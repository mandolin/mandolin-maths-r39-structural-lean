module
public import R39StarTop
@[expose] public section


open scoped BigOperators
namespace R39LayerThree
open R39RootBudget
variable {W : Type} [Fintype W] [DecidableEq W]
variable (E : W → W → Prop) [DecidableRel E] (l : W → ℕ)

def layer (j : ℕ) : Finset W := Finset.univ.filter (fun x => l x=j)
def eps (x : W) : ℤ := (layerEdges E l 3 x : ℤ)+2-layerEdges E l 1 x-l x
def incid (i j : ℕ) : ℕ := ∑ x∈layer l i, layerEdges E l j x

theorem incid_sym (sym : ∀ x y, E x y ↔ E y x) (i j : ℕ) :
    incid E l i j = incid E l j i := by
  classical
  have edges (k : ℕ) (x : W) : layerEdges E l k x = ∑ y ∈ layer l k, if E y x then 1 else 0 := by
    unfold layerEdges layer
    rw [←Finset.sum_filter]
    simp [Finset.filter_filter,and_comm]
  simp only [incid,edges]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => by simp only [sym y x]))

theorem restricted_eps (sym : ∀ x y, E x y ↔ E y x)
    (h1 : layerCard l 1=3) (h3 : layerCard l 3=5) :
    (∑ x∈layer l 1, eps E l x)+(∑ x∈layer l 3, eps E l x)
      = (incid E l 3 3 : ℤ)-incid E l 1 1-2 := by
  have weight (k : ℕ) : (∑ x∈layer l k, (l x : ℤ)) = (layerCard l k : ℤ)*k := by
    calc
      _ = ∑ _x∈layer l k, (k : ℤ) := Finset.sum_congr rfl (fun x hx =>
        congrArg (fun n : ℕ => (n:ℤ)) (Finset.mem_filter.mp hx).2)
      _ = _ := by simp [layer,layerCard]
  have hC (k : ℕ) : (layer l k).card=layerCard l k := rfl
  have H := incid_sym E l sym 1 3
  simp only [eps,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    nsmul_eq_mul,hC,weight,h1,h3,←Nat.cast_sum]
  unfold incid at H ⊢
  omega

theorem e33_directed_le_of_eps (sym : ∀ x y, E x y ↔ E y x)
    (h1 : layerCard l 1=3) (h3 : layerCard l 3=5)
    (nonneg : ∀ x, 0≤eps E l x) (total : (∑ x, eps E l x)=2)
    (h11 : incid E l 1 1≤4) : incid E l 3 3≤8 := by
  have hdis : Disjoint (layer l 1) (layer l 3) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have h := (Finset.mem_filter.mp hx).2
    have h' := (Finset.mem_filter.mp hy).2
    omega
  have hs := Finset.sum_le_sum_of_subset_of_nonneg
    (s := layer l 1 ∪ layer l 3) (t := Finset.univ) (f := eps E l)
    (Finset.subset_univ _) (fun x _ _ => nonneg x)
  rw [Finset.sum_union hdis,total,restricted_eps E l sym h1 h3] at hs
  omega

theorem eps_total_at_three
    (sym : ∀ x y, E x y ↔ E y x)
    (h27 : Fintype.card W=27) (h56 : (∑ x, l x)=56)
    (degree : ∀ x : W, (Finset.univ.filter (fun y : W => E y x)).card + l x = 8)
    (h1 : layerCard l 1=3) (h3 : layerCard l 3=5) :
    (∑ x, eps E l x)=2 := by
  have a := layer_edges_total E l 1 7 sym (fun x hx => by have H := degree x; omega)
  have b := layer_edges_total E l 3 5 sym (fun x hx => by have H := degree x; omega)
  change (∑ x, layerEdges E l 1 x) = layerCard l 1 * 7 at a
  change (∑ x, layerEdges E l 3 x) = layerCard l 3 * 5 at b
  simp only [eps,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,←Nat.cast_sum,a,b,h27,h56,h1,h3]
  decide

#print axioms eps_total_at_three
#print axioms restricted_eps
#print axioms e33_directed_le_of_eps
end R39LayerThree
