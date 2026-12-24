module
public import R39P56Bind
@[expose] public section


namespace R39P5Capacity

theorem q1_middle_requires_saturated_support
    (h s t w D : ℕ)
    (hlo : 11≤D)
    (h5s : s≤5-h) (h5t : t≤5-h) (hH : h≤3)
    (hw : w≤2) (hW : w=2 → False)
    (hD : D≤h+s+t+w) :
    h=0 ∧ s=5 ∧ t=5 ∧ w=1 ∧ D=11 := by
  have hw' : w≤1 := by
    by_contra! h'
    exact hW (by omega)
  omega

theorem q1_end_capacity_no
    (h s t w D : ℕ)
    (hlo : 11≤D) (hH : h≤3)
    (hw : w=1 ∨ w=2)
    (hW1 : w=1 → s+t≤6) (hW2 : w=2 → s+t≤5)
    (hD : D≤h+s+t+w) : False := by
  rcases hw with h'|h'
  · have H := hW1 h'; omega
  · have H := hW2 h'; omega

theorem q2_middle_capacity_no (e k d s D : ℕ)
    (he : e≤1) (hD : D≤e+k+d+s) (hs : s+k≤6)
    (hd : d≤2) (hd' : e=1 → d=0) (hlo : 9≤D) : False := by
  by_cases h : e=1
  · have hz := hd' h
    omega
  · omega

theorem q2_endpoint_capacity_equal
    (kr ks s D m : ℕ) (b : Bool)
    (hdeg : kr+ks≤4) (hks : ks≤3)
    (hD : D≤1+kr+ks+s)
    (hSupBoth : b=true → s+kr+ks≤6)
    (hSupOne : b=false → s+kr≤5)
    (hDexact : D=m-28) (hm : 37≤m) :
    b=false ∧ ks=3 ∧ kr≤1 ∧ s+kr=5 ∧ D=9 ∧ m=37 := by
  cases b
  · have h := hSupOne rfl
    exact ⟨rfl,by omega,by omega,by omega,by omega,by omega⟩
  · have h := hSupBoth rfl
    omega

#print axioms q1_middle_requires_saturated_support
#print axioms q1_end_capacity_no
#print axioms q2_middle_capacity_no
#print axioms q2_endpoint_capacity_equal
end R39P5Capacity
