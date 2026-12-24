module
public import R39Q2EqEight
@[expose] public section

open scoped BigOperators
namespace R39DoubleLedger
open R39LayerThree R39RootBudget
variable {W : Type} [Fintype W] [LinearOrder W]
variable (E : W → W → Prop) [DecidableRel E] (l : W → ℕ)

theorem layerEdges_as_filter (j : ℕ) (x : W) :
    layerEdges E l j x=((layer l j).filter (fun y => E y x)).card := by
  unfold layerEdges layer
  rw [Finset.filter_filter]
  congr 1
  ext y
  simp [and_comm]

/-- The actual names come from degrees, with no enumeration of five-point graphs. -/
theorem q2_name_triples (z r s y d : W)
    (sym : ∀ a b, E a b ↔ E b a) (irr : ∀ a, ¬E a a)
    (ones : layer l 1={z,r,s}) (rz : r≠z) (sz : s≠z) (rs : r≠s)
    (hz : layerEdges E l 3 z=0) (hr : layerEdges E l 3 r=1) (hs : layerEdges E l 3 s=0)
    (hy : l y=3) (hd : l d=3) (yd : y≠d) (noYD : ¬E y d) (redRY : E r y)
    (h5 : layerCard l 3=5)
    (er : ∀ x, x≠z → x≠r → eps E l x=0) :
    (∀ x, l x=3 → layerEdges E l 1 x=if x=y then 1 else 0) ∧
      ∃ v0 v1 v2 : W,
        ((layer l 3).filter (fun x => E x y))={v1,v2} ∧
        ((layer l 3).filter (fun x => E x d))={v0} ∧
        v1≠v2 ∧ v0≠v1 ∧ v0≠v2 ∧
        v0≠y ∧ v0≠d ∧ v1≠y ∧ v1≠d ∧ v2≠y ∧ v2≠d ∧
        layer l 3={y,d,v0,v1,v2} := by
  classical
  let S := layer l 3
  let N (x : W) := S.filter (fun w => E w x)
  have inS (x : W) : x∈S ↔ l x=3 := by simp [S,layer]
  have er1 : E y r := (sym _ _).mp redRY
  have myr : y∈N r := Finset.mem_filter.mpr ⟨(inS y).mpr hy,er1⟩
  have nR : N r={y} := by
    have H := layerEdges_as_filter E l 3 r
    change _=(N r).card at H
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (H.symm.trans hr)
    have hxy : y=x := by simpa [hx] using myr
    simpa [←hxy] using hx
  have nZ : N z=∅ := by
    have H := layerEdges_as_filter E l 3 z
    exact Finset.card_eq_zero.mp (H.symm.trans hz)
  have nS : N s=∅ := by
    have H := layerEdges_as_filter E l 3 s
    exact Finset.card_eq_zero.mp (H.symm.trans hs)
  have blackZ (x : W) (hx : x∈S) : ¬E z x := by
    intro h
    have H : x∈N z := Finset.mem_filter.mpr ⟨hx,(sym _ _).mp h⟩
    simpa [nZ] using H
  have blackS (x : W) (hx : x∈S) : ¬E s x := by
    intro h
    have H : x∈N s := Finset.mem_filter.mpr ⟨hx,(sym _ _).mp h⟩
    simpa [nS] using H
  have redR (x : W) (hx : x∈S) : E r x ↔ x=y := by
    constructor
    · intro h
      have H : x∈N r := Finset.mem_filter.mpr ⟨hx,(sym _ _).mp h⟩
      simpa [nR] using H
    · rintro rfl
      exact redRY
  have d1 (x : W) (hx : l x=3) : layerEdges E l 1 x=if x=y then 1 else 0 := by
    rw [layerEdges_as_filter E l 1 x,ones]
    have hx' := (inS x).mpr hx
    simp [Finset.filter_insert,Finset.filter_singleton,blackZ x hx',blackS x hx',redR x hx'] <;> split <;> simp
  have z1 : l z=1 := by
    have H : z∈layer l 1 := by rw [ones]; simp
    exact (Finset.mem_filter.mp H).2
  have r1 : l r=1 := by
    have H : r∈layer l 1 := by rw [ones]; simp
    exact (Finset.mem_filter.mp H).2
  have Nsize (x : W) (hx : l x=3) : (N x).card=if x=y then 2 else 1 := by
    have hz : x≠z := fun h => by rw [h,z1] at hx; omega
    have hr : x≠r := fun h => by rw [h,r1] at hx; omega
    have ee := er x hz hr
    unfold eps at ee
    rw [layerEdges_as_filter E l 3 x,d1 x hx,hx] at ee
    change ((N x).card:ℤ)+2-(if x=y then (1:ℕ) else 0)-3=0 at ee
    by_cases H : x=y <;> simp [H] at ee ⊢ <;> omega
  have two : (N y).card=2 := by simp [Nsize y hy]
  have one : (N d).card=1 := by simp [Nsize d hd,yd.symm]
  obtain ⟨v1,v2,n12,Ny⟩ := Finset.card_eq_two.mp two
  obtain ⟨v0,Nd⟩ := Finset.card_eq_one.mp one
  have my₁ : v1∈N y := by simp [Ny]
  have my₂ : v2∈N y := by simp [Ny]
  have md₀ : v0∈N d := by simp [Nd]
  have S₁ : v1∈S := (Finset.mem_filter.mp my₁).1
  have S₂ : v2∈S := (Finset.mem_filter.mp my₂).1
  have S₀ : v0∈S := (Finset.mem_filter.mp md₀).1
  have e₁ := (Finset.mem_filter.mp my₁).2
  have e₂ := (Finset.mem_filter.mp my₂).2
  have e₀ := (Finset.mem_filter.mp md₀).2
  have n1y : v1≠y := fun h => irr y (h ▸ e₁)
  have n2y : v2≠y := fun h => irr y (h ▸ e₂)
  have n0d : v0≠d := fun h => irr d (h ▸ e₀)
  have n0y : v0≠y := fun h => noYD (h ▸ e₀)
  have n1d : v1≠d := fun h => noYD ((sym _ _).mp (h ▸ e₁))
  have n2d : v2≠d := fun h => noYD ((sym _ _).mp (h ▸ e₂))
  have differs (v : W) (hv : v∈S) (hvY : v≠y) (ev : E v y) : v0≠v := by
    intro h
    have hyN : y∈N v := Finset.mem_filter.mpr ⟨(inS y).mpr hy,(sym _ _).mp ev⟩
    have hdN : d∈N v := Finset.mem_filter.mpr ⟨(inS d).mpr hd,(sym _ _).mp (h ▸ e₀)⟩
    have h2 : ({y,d}:Finset W).card≤(N v).card := Finset.card_le_card (by
      intro u hu; rcases Finset.mem_insert.mp hu with rfl|H
      · exact hyN
      · exact (Finset.mem_singleton.mp H).symm ▸ hdN)
    rw [Finset.card_pair yd,Nsize v ((inS v).mp hv),if_neg hvY] at h2
    omega
  have n01 := differs v1 S₁ n1y e₁
  have n02 := differs v2 S₂ n2y e₂
  have hf : ({y,d,v0,v1,v2}:Finset W).card=5 := by
    simp [Finset.card_insert_of_notMem,yd,n0y.symm,n0d.symm,n1y.symm,n2y.symm,n1d.symm,n2d.symm,n01,n02,n12]
  have sub : ({y,d,v0,v1,v2}:Finset W)⊆S := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact (inS _).mpr hy
    · exact (inS _).mpr hd
    · exact S₀
    · exact S₁
    · exact S₂
  have eqS : S={y,d,v0,v1,v2} := (Finset.eq_of_subset_of_card_le sub (by change layerCard l 3≤_; omega)).symm
  exact ⟨d1,v0,v1,v2,Ny,Nd,n12,n01,n02,n0y,n0d,n1y,n1d,n2y,n2d,eqS⟩

#print axioms q2_name_triples
end R39DoubleLedger

