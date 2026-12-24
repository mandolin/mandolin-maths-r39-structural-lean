module
public import R39P6QOneTwo
@[expose] public section


namespace R39SelectedRoot
open R39StarTop R39P56Root R39P56Tags R39P56Support R39P56Singleton
open R39LowClassification R39MuNames
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_p6_missing_t_four_forces (u v : V) (P : ActualP6Capacity R u v)
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8) (huv : R u v)
    (r s : V) (hr : r∈qSet R u P.z v) (hs : s∈qSet R u P.z v)
    (tr : tag R (left R u v) r={P.E (some P.k,false)})
    (ts : tag R (left R u v) s={P.E (some P.j,false)}) :
    R r s ∧ R s (P.E (some P.i,true)) ∧ R r (P.E (some P.j,true)) := by
  classical
  let A := left R u v
  let Z := resid R u P.z
  let T := block R u P.z v
  let x := P.E (some P.i,true)
  let y := P.E (some P.k,true)
  let z := P.E (some P.j,true)
  let i := P.E (some P.i,false)
  let j := P.E (some P.j,false)
  let k := P.E (some P.k,false)
  have inNeg (a : V) (ha : a∈qSet R u P.z v) : a∈Z ∧ ¬R v a := by
    exact ⟨(Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2.1⟩
  have hX : x∈T := (P.T _).mpr ⟨P.i,rfl⟩
  have hY : y∈T := (P.T _).mpr ⟨P.k,rfl⟩
  have hZ : z∈T := (P.T _).mpr ⟨P.j,rfl⟩
  have tx : tag R A x={i} := P.singles P.i P.ids.1 P.ids.2.1
  have ty : tag R A y={j,k} := P.double2
  have tz : tag R A z={i,j} := P.double1
  have S := P.setup
  have bT : ∀ a∈T, ∀ b∈T, ¬R a b :=
    (actual_single_root_T_exact R u P.z v P.roots.1 S.sym S.tri h8 huv P.roots.2.2.1).2
  have ji : j≠i := fun h => P.ids.1 ((Option.some.inj (congrArg Prod.fst (P.E.injective h))).symm)
  have jk : j≠k := fun h => P.ids.2.2 (Option.some.inj (congrArg Prod.fst (P.E.injective h)))
  have kz : k≠j := jk.symm
  have hY' : tag R A y={k,j} := ty.trans (Finset.pair_comm _ _)
  have hZ' : tag R A z={j,i} := tz.trans (Finset.pair_comm _ _)
  have ry : ¬R r y := shared_tag_black R A r y k S.sym S.tri (by rw [show tag R A r={k} from tr]; exact Finset.mem_singleton_self _) (by rw [ty]; simp)
  have xy : ¬R x y := bT _ hX _ hY
  have xz : ¬R x z := bT _ hX _ hZ
  have yz : ¬R y z := bT _ hY _ hZ
  have rs : R r s := actual_H_edge_red R S r s k j (inNeg _ hr).1 (inNeg _ hs).1 kz tr ts
    ⟨y,(Finset.mem_filter.mp hY).1,hY'⟩
  have sx : R s x := actual_H_edge_red R S s x j i (inNeg _ hs).1 (Finset.mem_filter.mp hX).1 ji ts tx
    ⟨z,(Finset.mem_filter.mp hZ).1,hZ'⟩
  have rx : ¬R r x := fun hh => S.tri _ _ _ rs sx ((S.sym _ _).mp hh)
  have noR (a : V) (ha : a∈T) : r≠a := fun H => (inNeg _ hr).2 (H.symm ▸ (Finset.mem_filter.mp ha).2)
  have nxy : x≠y := fun H => P.ids.2.1 (Option.some.inj (congrArg Prod.fst (P.E.injective H)))
  have nxz : x≠z := fun H => P.ids.1 (Option.some.inj (congrArg Prod.fst (P.E.injective H)))
  have nyz : y≠z := fun H => P.ids.2.2 ((Option.some.inj (congrArg Prod.fst (P.E.injective H))).symm)
  have h4 : ({r,z,x,y} : Finset V).card=4 := by
    simp [Finset.card_insert_of_notMem,noR _ hZ,noR _ hX,noR _ hY,nxz.symm,nyz.symm,nxy]
  refine ⟨rs,sx,?_⟩
  refine actual_four_forced_by_five_black R S r z x y {i,j,k} h4 ?_
    (card_three_le i j k) rx ry (fun H => xz ((S.sym _ _).mp H)) (fun H => yz ((S.sym _ _).mp H)) xy
  intro a ha
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with hh|hh|hh|hh <;> subst a
  · exact ⟨(inNeg _ hr).1,by change tag R A r ⊆ {i,j,k}; rw [show tag R A r={k} from tr]; simp⟩
  · exact ⟨(Finset.mem_filter.mp hZ).1,by change tag R A z ⊆ {i,j,k}; rw [tz]; simp⟩
  · exact ⟨(Finset.mem_filter.mp hX).1,by change tag R A x ⊆ {i,j,k}; rw [tx]; simp⟩
  · exact ⟨(Finset.mem_filter.mp hY).1,by change tag R A y ⊆ {i,j,k}; rw [ty]; simp⟩

#print axioms actual_p6_missing_t_four_forces
end R39SelectedRoot

