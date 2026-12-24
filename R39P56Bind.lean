module
public import R39P56Zero
@[expose] public section


namespace R39P56Bind
open Classical
open R39P56Tags R39P56Support
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem T_missing_double_support_disjoint {P Z : Finset V} {beta : V}
    (S : Setup R P Z beta) (T : Finset V)
    (htBlack : ∀ x∈T, ∀ y∈T, ¬R x y)
    (r w t a b : V) (hr : r∈Z) (hw : w∈Z) (hrT : r∈T) (hwT : w∈T)
    (hta : t≠a) (htb : t≠b) (hab : a≠b)
    (tr : tag R P r={t}) (tw : tag R P w={a,b}) :
    ¬(HasDouble R P Z a t ∧ HasDouble R P Z b t) := by
  rintro ⟨⟨ya,ha,ta⟩,⟨yb,hb,tb⟩⟩
  have hsingle (x p q : V) (htx : tag R P x={p,q}) (hne : p≠q) : r≠x := by
    intro h
    have h' := congrArg Finset.card (tr.symm.trans (h ▸ htx))
    rw [Finset.card_singleton,Finset.card_pair hne] at h'
    omega
  have hrw := hsingle w a b tw hab
  have hry := hsingle ya a t ta hta.symm
  have hrz := hsingle yb b t tb htb.symm
  have hwy : w≠ya := by
    intro h
    have he : ({a,b} : Finset V)={a,t} := tw.symm.trans (h ▸ ta)
    have h' : b∈({a,t} : Finset V) := by rw [←he]; simp
    simpa [Ne.symm hab, Ne.symm htb] using h'
  have hwz : w≠yb := by
    intro h
    have he : ({a,b} : Finset V)={b,t} := tw.symm.trans (h ▸ tb)
    have h' : a∈({b,t} : Finset V) := by rw [←he]; simp
    simpa [hab, Ne.symm hta] using h'
  have hyz : ya≠yb := by
    intro h
    have he : ({a,t} : Finset V)={b,t} := ta.symm.trans (h ▸ tb)
    have h' : a∈({b,t} : Finset V) := by rw [←he]; simp
    simpa [hab, Ne.symm hta] using h'
  have h4 : ({r,w,ya,yb} : Finset V).card=4 := by
    simp [Finset.card_insert_of_notMem,hrw,hry,hrz,hwy,hwz,hyz]
  exact htBlack r hrT w hwT (actual_missing_double_forces_support_red R S r w ya yb t a b
    hr hw ha hb h4 tr tw ta tb)

theorem actual_four_single_missing_T_disjoint {P Z : Finset V} {beta : V}
    (S : Setup R P Z beta) (T : Finset V)
    (htBlack : ∀ x∈T, ∀ y∈T, ¬R x y)
    (animal target : Fin 4 → V)
    (hZ : ∀ i, animal i∈Z) (hT : ∀ i, animal i∈T)
    (hTag : ∀ i, tag R P (animal i)={target i})
    (w a b : V) (hw : w∈Z) (hwT : w∈T) (hab : a≠b)
    (hna : ∀ i, target i≠a) (hnb : ∀ i, target i≠b)
    (tw : tag R P w={a,b}) :
    Disjoint (Finset.univ.filter (fun i => HasDouble R P Z a (target i)))
      (Finset.univ.filter (fun i => HasDouble R P Z b (target i))) := by
  classical
  apply Finset.disjoint_left.mpr
  intro i h1 h2
  exact T_missing_double_support_disjoint R S T htBlack (animal i) w (target i) a b
    (hZ i) hw (hT i) hwT (hna i) (hnb i) hab (hTag i) tw
    ⟨(Finset.mem_filter.mp h1).2,(Finset.mem_filter.mp h2).2⟩

#print axioms T_missing_double_support_disjoint
#print axioms actual_four_single_missing_T_disjoint
end R39P56Bind
namespace R39P56Bind
open Classical
open R39P56Tags R39P56Support
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_q0_double_inventory {P Z : Finset V} {beta : V}
    (S : Setup R P Z beta) (T : Finset V)
    (htBlack : ∀ x∈T, ∀ y∈T, ¬R x y)
    (animal p : Fin 4 → V) (a : Fin 3 ↪ V)
    (hZ : ∀ i, animal i∈Z) (hT : ∀ i, animal i∈T)
    (hTag : ∀ i, tag R P (animal i)={p i})
    (hdisj : ∀ i j, p i≠a j)
    (hP : ∀ x∈P, (∃ i, p i=x) ∨ ∃ j, a j=x) :
    let Sup (j : Fin 3) := Finset.univ.filter (fun i : Fin 4 => HasDouble R P Z (a j) (p i))
    (Z.filter (fun w => (tag R P w).card=2)).card ≤ (∑ j : Fin 3,(Sup j).card)+3 := by
  classical
  let M := Finset.univ.map a
  let F := Z.filter (fun w => (tag R P w).card=2 ∧ tag R P w⊆M)
  let Q (j : Fin 3) := Z.filter (fun w => ∃ i : Fin 4, tag R P w={a j,p i})
  let Sup (j : Fin 3) := Finset.univ.filter (fun i : Fin 4 => HasDouble R P Z (a j) (p i))
  let All := Z.filter (fun w => (tag R P w).card=2)
  have hF : F.card≤3 := R39P56Zero.actual_three_missing_double_count R S F M (Finset.filter_subset _ _)
    (by simp [M]) (fun x hx => (Finset.mem_filter.mp hx).2)
  have hQ (j : Fin 3) : (Q j).card≤(Sup j).card := by
    have data (w : {w : V // w∈Q j}) : ∃ i : Fin 4, tag R P w.val={a j,p i} :=
      (Finset.mem_filter.mp w.property).2
    let f (w : {w : V // w∈Q j}) : Fin 4 := Classical.choose (data w)
    have hwSpec (w : {w : V // w∈Q j}) : tag R P w.val={a j,p (f w)} :=
      Classical.choose_spec (data w)
    have fw (w : {w : V // w∈Q j}) : f w∈Sup j :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,w.val,(Finset.mem_filter.mp w.property).1,hwSpec w⟩
    let emb : {w : V // w∈Q j} ↪ {i : Fin 4 // i∈Sup j} := ⟨fun w => ⟨f w,fw w⟩,by
      intro x y he
      have hxy : f x=f y := congrArg Subtype.val he
      apply Subtype.ext
      have hx := (Finset.mem_filter.mp x.property).1
      have hy := (Finset.mem_filter.mp y.property).1
      have hxTag : tag R P x.val={p (f x),a j} := by rw [hwSpec,Finset.pair_comm]
      have hyTag : tag R P y.val={p (f x),a j} := by rw [hwSpec,hxy,Finset.pair_comm]
      have notSingle (w : V) (hw : tag R P w={p (f x),a j}) : animal (f x)≠w := by
        intro hh
        have hh' : tag R P (animal (f x))={p (f x),a j} := hh.symm ▸ hw
        have hc := congrArg Finset.card ((hTag (f x)).symm.trans hh')
        rw [Finset.card_singleton,Finset.card_pair (hdisj _ _)] at hc
        omega
      have hnotP (z : V) (hz : z∈Z) : z∉P :=
        fun h => Finset.disjoint_left.mp S.disj hz h
      have hnotB (z : V) (hz : z∈Z) : beta≠z := fun h => S.betaZ (h.symm ▸ hz)
      have hb (z : V) (hz : z∈Z) : ¬R beta z := S.betaBlack _ (Finset.mem_union_left _ hz)
      exact actual_support_double_unique R beta (animal (f x)) x.val y.val P (p (f x)) (a j)
        S.sym S.irr S.tri S.h9 S.p7 S.pBlack
        (hnotP _ (hZ _)) (hnotP _ hx) (hnotP _ hy)
        (notSingle _ hxTag) (notSingle _ hyTag) S.betaP
        (hnotB _ (hZ _)) (hnotB _ hx) (hnotB _ hy)
        (fun z hz => S.betaBlack z (Finset.mem_union_right _ hz))
        ⟨hb _ (hZ _),hb _ hx,hb _ hy⟩ (hTag _) hxTag hyTag⟩
    simpa using Fintype.card_le_of_embedding emb
  have hAll : All ⊆ F∪Finset.univ.biUnion Q := by
    intro w hw
    obtain ⟨hwZ,hw2⟩ := Finset.mem_filter.mp hw
    obtain ⟨x,y,hxy,hTag2⟩ := Finset.card_eq_two.mp hw2
    have hx : x∈P := (Finset.mem_filter.mp (by rw [hTag2]; simp : x∈tag R P w)).1
    have hy : y∈P := (Finset.mem_filter.mp (by rw [hTag2]; simp : y∈tag R P w)).1
    rcases hP x hx with ⟨i,hi⟩|⟨i,hi⟩ <;> rcases hP y hy with ⟨j,hj⟩|⟨j,hj⟩
    · exfalso
      have hn : p i≠p j := fun h => hxy (hi.symm.trans (h.trans hj))
      have ht : tag R P w={p i,p j} := by rw [hi,hj,hTag2]
      exact htBlack _ (hT i) _ (hT j) (actual_H_edge_red R S _ _ _ _
        (hZ i) (hZ j) hn (hTag i) (hTag j) ⟨w,hwZ,ht⟩)
    · apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hwZ,i,?_⟩⟩
      rw [hi,hj,hTag2,Finset.pair_comm]
    · apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hwZ,j,?_⟩⟩
      rw [hi,hj,hTag2]
    · apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨hwZ,hw2,?_⟩
      rw [hTag2]
      apply Finset.insert_subset
      · exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩
      · exact Finset.singleton_subset_iff.mpr (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,hj⟩)
  have h1 := Finset.card_le_card hAll
  have h2 := Finset.card_union_le F (Finset.univ.biUnion Q)
  have h3 := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin 3))) (t := Q)
  have h4 : (∑ j : Fin 3,(Q j).card) ≤ ∑ j : Fin 3,(Sup j).card :=
    Finset.sum_le_sum (fun j _ => hQ j)
  change All.card ≤ (∑ j : Fin 3,(Sup j).card)+3
  omega

#print axioms actual_q0_double_inventory
end R39P56Bind
namespace R39P56Bind
open Classical
open R39P56Tags R39P56Support
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

/-- Both q=0 exclusions only need a single T-missing double. In particular
the P6 use is independent of the later b1≤3 hypothesis. -/
theorem actual_zero_single_no {P Z : Finset V} {beta : V}
    (S : Setup R P Z beta) (T : Finset V)
    (htBlack : ∀ x∈T, ∀ y∈T, ¬R x y)
    (animal p : Fin 4 → V) (a : Fin 3 ↪ V)
    (hZ : ∀ i, animal i∈Z) (hT : ∀ i, animal i∈T)
    (hTag : ∀ i, tag R P (animal i)={p i})
    (hdisj : ∀ i j, p i≠a j)
    (hP : ∀ x∈P, (∃ i, p i=x) ∨ ∃ j, a j=x)
    (w : V) (hwZ : w∈Z) (hwT : w∈T) (tw : tag R P w={a 0,a 1})
    (m : ℕ) (hm : 37≤m)
    (hcount : (Z.filter (fun z => (tag R P z).card=2)).card=m-24) :
    False := by
  let Sup (j : Fin 3) := Finset.univ.filter (fun i : Fin 4 => HasDouble R P Z (a j) (p i))
  have hInv := actual_q0_double_inventory R S T htBlack animal p a hZ hT hTag hdisj hP
  change (Z.filter (fun z => (tag R P z).card=2)).card ≤ (∑ j : Fin 3,(Sup j).card)+3 at hInv
  have hsum : (∑ j : Fin 3,(Sup j).card) = (Sup 0).card+(Sup 1).card+(Sup 2).card := by
    have huniv : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by decide
    rw [huniv]
    simp [Finset.sum_insert,Nat.add_assoc]
  rw [hcount,hsum] at hInv
  have hd := actual_four_single_missing_T_disjoint R S T htBlack animal p hZ hT hTag
    w (a 0) (a 1) hwZ hwT (fun h => (by decide : (0 : Fin 3)≠1) (a.injective h))
    (fun i => hdisj i 0) (fun i => hdisj i 1) tw
  change Disjoint (Sup 0) (Sup 1) at hd
  exact R39P56Zero.actual_p6_zero_single_capacity (Sup 0) (Sup 1) (Sup 2) hd
    (m-24) 3 m (by omega) hInv hm rfl

#print axioms actual_zero_single_no
end R39P56Bind
