module
public import R39Q2CenterRowSix
public import R39Q2TripleLabels
@[expose] public section

open scoped Classical
namespace R39DoubleLedger
open R39P56Tags R39P56Support R39P56Root R39P56Singleton R39SelectedRoot
open R39LayerThree R39StarTop R39RootActual R39CrossActual R39RootBudget R39Skeleton
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_p6_q2_two_rows (u v : V) (C : ActualP6Capacity R u v)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (hcap : ∀ a b, a≠b → ¬R a b → (Finset.univ.filter (fun x => R a x ∧ R b x)).card≤3)
    (h36 : Fintype.card V=36) (huv : R u v)
    (hr : ∀ q : RootBlack R u, actualLabel R u q=1 ∨ actualLabel R u q=2 ∨ actualLabel R u q=3)
    (rows : ∀ x, layerEdges (inside R u) (actualLabel R u) 1 x+actualLabel R u x ≤
      layerEdges (inside R u) (actualLabel R u) 3 x+2)
    (low : layerCard (actualLabel R u) 1≤3)
    (hq : (qSet R u C.z v).card=2) :
    ((resid R u C.z).filter (R (C.E (none,false)))).card=6 ∧
    ((resid R u C.z).filter (R (C.E (some C.k,false)))).card=6 := by
  classical
  let P := left R u v
  let Z := resid R u C.z
  let t := C.E (none,false)
  let j := C.E (some C.j,false)
  let k := C.E (some C.k,false)
  let S : Setup R P Z C.z := C.setup
  have ttP : t∈P := (C.left _).mpr ⟨none,rfl⟩
  have kkP : k∈P := (C.left _).mpr ⟨some C.k,rfl⟩
  have hT := (actual_single_root_T_exact R u C.z v C.roots.1 sym tri h8 huv C.roots.2.2.1).2
  have hW : (q2Leaves R u C.z v).card=4 := actual_capacity_T_four R u v C
  have cap (a : V) (ha : a∈P) : (Z.filter (R a)).card≤6 :=
    actual_left_residual_row_le_six R u C.z v a sym irr tri h9 h8 huv C.roots.2.2.1 C.roots.2.1 C.roots.2.2.2 ha
  obtain ⟨_,_,_,_,a,b,p,q,m,hab,hpq,hQ,ta,tb,hM,hTemp⟩ :=
    actual_p6_q2_ten_doubles R u v C sym irr tri h9 h8 hcap h36 huv hr low hq
  obtain ⟨mt,ori⟩ := actual_p6_ten_missing_t R u v C hT a b p q m hab hpq hQ ta tb hM hTemp
  have missing : t∉targets R P Z := (Finset.mem_sdiff.mp (show t∈P \ targets R P Z by rw [hM,mt]; simp [t])).2
  have oriData :
      ∃ r s : V, r∈qSet R u C.z v ∧ s∈qSet R u C.z v ∧ tag R P r={k} ∧ tag R P s={j} ∧
        R39ActualTenDouble.Template (q2Leaves R u C.z v) (q2Wings R u C.z v k) (q2Wings R u C.z v j)
          (q2LeafSupport R u C.z v t) (decide (HasDouble R P Z k j))
          (decide (HasDouble R P Z t k)) (decide (HasDouble R P Z t j)) := by
    have ha : a∈qSet R u C.z v := by simp [hQ]
    have hb : b∈qSet R u C.z v := by simp [hQ]
    rcases ori with ⟨H,K⟩|⟨H,K⟩
    · exact ⟨a,b,ha,hb,ta.trans (congrArg (fun x => ({x}:Finset V)) H),
        tb.trans (congrArg (fun x => ({x}:Finset V)) K),by simpa only [H,K,mt] using hTemp⟩
    · have Ee : (decide (HasDouble R P Z p q):Bool)=decide (HasDouble R P Z q p) := by
        congr 1
        apply propext
        constructor <;> rintro ⟨x,hx,tx⟩ <;> exact ⟨x,hx,tx.trans (Finset.pair_comm _ _)⟩
      change R39ActualTenDouble.Template _ _ _ _ (decide (HasDouble R P Z p q)) _ _ at hTemp
      have HH := actual_ten_template_symm _ _ _ _ _ _ _ hTemp
      rw [Ee] at HH
      exact ⟨b,a,hb,ha,tb.trans (congrArg (fun x => ({x}:Finset V)) H),
        ta.trans (congrArg (fun x => ({x}:Finset V)) K),by simpa only [H,K,mt] using HH⟩
  obtain ⟨r,s,hR,hS,tr,ts,ht⟩ := oriData
  have ne : k≠j := fun H => C.ids.2.2 (Option.some.inj
    (congrArg (fun x : R39MuNames.Vert => x.1) (C.E.injective H))).symm
  have center : HasDouble R P Z k j := by
    refine ⟨C.E (some C.k,true),(Finset.mem_filter.mp ((C.T _).mpr ⟨C.k,rfl⟩)).1,?_⟩
    exact C.double2.trans (Finset.pair_comm _ _)
  have ht' : R39ActualTenDouble.Template (q2Leaves R u C.z v) (q2Wings R u C.z v k) (q2Wings R u C.z v j)
      (q2LeafSupport R u C.z v t) true (decide (HasDouble R P Z t k)) (decide (HasDouble R P Z t j)) :=
    (decide_eq_true center) ▸ ht
  obtain ⟨_,full,cases⟩ := ht'.elim (fun H => ((show (true:Bool)≠false by decide) H.1).elim) id
  have five : 5≤(supportSet R P Z t).card := by
    rcases cases with ⟨H,_,_,_⟩|⟨_,H,_,_⟩
    · exact actual_q2_full_support_five R u C.z v r k t S hR tr hW full (of_decide_eq_true H)
    · exact actual_q2_full_support_five R u C.z v s j t S hS ts hW full (of_decide_eq_true H)
  have kc : ((q2Wings R u C.z v k).card=1 ∧ HasDouble R P Z t k) ∨
      (q2Wings R u C.z v k).card=3 := by
    rcases cases with ⟨H,_,K,_⟩|⟨_,_,K,_⟩
    · exact Or.inl ⟨K,of_decide_eq_true H⟩
    · exact Or.inr K
  obtain ⟨w0,w1,w2,n01,n02,n12,e0,e1,e2,roster⟩ :=
    actual_p6_q2_triple_names R u v C sym irr tri h9 h8 hcap h36 huv hr rows low hq
  obtain ⟨h0Z,_,h0C⟩ := roster w0 (by simp)
  obtain ⟨h1Z,_,h1C⟩ := roster w1 (by simp)
  obtain ⟨h2Z,_,h2C⟩ := roster w2 (by simp)
  have om0 := (actual_q2_named_triple_targets R u v C hT w0 h0Z h0C).1 e0
  obtain ⟨rowT,noT⟩ := actual_q2_t_row_six_and_omit R S t w0 missing five h0Z h0C om0 (cap t ttP)
  have om1 := (actual_q2_named_triple_targets R u v C hT w1 h1Z h1C).2 e1 (noT w1 h1Z h1C n01.symm)
  have om2 := (actual_q2_named_triple_targets R u v C hT w2 h2Z h2C).2 e2 (noT w2 h2Z h2C n02.symm)
  exact ⟨rowT,actual_q2_center_row_six R u C.z v r s k j t w1 w2 S hR hS tr ts ne missing center kc
    ⟨h1Z,h1C,om1⟩ ⟨h2Z,h2C,om2⟩ n12 (cap k kkP)⟩

#print axioms actual_p6_q2_two_rows
end R39DoubleLedger

