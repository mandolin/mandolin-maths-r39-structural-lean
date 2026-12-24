module
public import R39Q2BlackW3
@[expose] public section

open scoped BigOperators
namespace R39DoubleLedger
open R39Skeleton
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

def q2Mu (a b : V) : ℕ :=
  ((((Finset.univ.filter (R a)).erase b) ×ˢ
    ((Finset.univ.filter (R b)).erase a)).filter (fun k => R k.1 k.2)).card

theorem actual_red_w3_mu (a b : V)
    (sym : ∀ x y, R x y ↔ R y x) (hab : R a b)
    (reg : ∀ x : V, (Finset.univ.filter (R x)).card=8) :
    Fintype.card (W3Tail R a b)=15+q2Mu R a b := by
  classical
  let A := Finset.univ.filter (R a)
  let B := Finset.univ.filter (R b)
  let F := (A ×ˢ B).filter (fun p => R p.1 p.2)
  let f : V ↪ V×V := ⟨fun x => (b,x),fun _ _ h => congrArg Prod.snd h⟩
  let g : V ↪ V×V := ⟨fun x => (x,a),fun _ _ h => congrArg Prod.fst h⟩
  let X := B.map f
  let Y := (A.erase b).map g
  let M := ((A.erase b) ×ˢ (B.erase a)).filter (fun p => R p.1 p.2)
  have ba : R b a := (sym _ _).mp hab
  have baB : a∈B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ba⟩
  have abA : b∈A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab⟩
  have memX (p : V×V) : p∈X ↔ p.1=b ∧ p.2∈B := by
    constructor
    · rintro h
      obtain ⟨_,hh,rfl⟩ := Finset.mem_map.mp h
      exact ⟨rfl,hh⟩
    · rintro ⟨h,hB⟩
      exact Finset.mem_map.mpr ⟨p.2,hB,Prod.ext h.symm rfl⟩
  have memY (p : V×V) : p∈Y ↔ p.1∈A.erase b ∧ p.2=a := by
    constructor
    · rintro h
      obtain ⟨_,hh,rfl⟩ := Finset.mem_map.mp h
      exact ⟨hh,rfl⟩
    · rintro ⟨hA,h⟩
      exact Finset.mem_map.mpr ⟨p.1,hA,Prod.ext rfl h.symm⟩
  have EQ : F=(X∪Y)∪M := by
    ext p
    simp only [F,M,Finset.mem_union,Finset.mem_filter,Finset.mem_product,Finset.mem_erase,memX,memY]
    constructor
    · rintro ⟨⟨pa,pb⟩,pr⟩
      by_cases H : p.1=b
      · exact Or.inl (Or.inl ⟨H,pb⟩)
      · by_cases J : p.2=a
        · exact Or.inl (Or.inr ⟨⟨H,pa⟩,J⟩)
        · exact Or.inr ⟨⟨⟨H,pa⟩,⟨J,pb⟩⟩,pr⟩
    · rintro ((⟨h,pb⟩|⟨⟨_,pa⟩,h⟩)|⟨⟨⟨_,pa⟩,⟨_,pb⟩⟩,pr⟩)
      · exact ⟨⟨h.symm ▸ abA,pb⟩,h.symm ▸ (Finset.mem_filter.mp pb).2⟩
      · exact ⟨⟨pa,h.symm ▸ baB⟩,h.symm ▸ (sym _ _).mp (Finset.mem_filter.mp pa).2⟩
      · exact ⟨⟨pa,pb⟩,pr⟩
  have disXY : Disjoint X Y := Finset.disjoint_left.mpr (fun p hx hy =>
    (Finset.mem_erase.mp ((memY p).mp hy).1).1 ((memX p).mp hx).1)
  have disM : Disjoint (X∪Y) M := by
    apply Finset.disjoint_left.mpr
    intro p hp hm
    obtain ⟨pA,pB⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hm).1
    rcases Finset.mem_union.mp hp with h|h
    · exact (Finset.mem_erase.mp pA).1 ((memX p).mp h).1
    · exact (Finset.mem_erase.mp pB).1 ((memY p).mp h).2
  have cX : X.card=8 := (Finset.card_map _).trans (reg b)
  have cY : Y.card=7 := by
    have hc := Finset.card_erase_add_one abA
    have h8 : A.card=8 := reg a
    change ((A.erase b).map g).card=7
    rw [Finset.card_map]
    omega
  have wf : Fintype.card (W3Tail R a b)=F.card := by
    unfold W3Tail
    rw [Fintype.card_subtype]
    apply congrArg Finset.card
    ext p
    simp only [F,A,B,Finset.mem_filter,Finset.mem_product,Finset.mem_univ,true_and]
    rw [sym p.2 b]
    tauto
  have cm : M.card=q2Mu R a b := rfl
  rw [wf,EQ,Finset.card_union_of_disjoint disM,Finset.card_union_of_disjoint disXY,cX,cY,cm]

theorem actual_w4_as_first_sum (a b : V) :
    Fintype.card (W4Actual R a b)=
      ∑ p : {p : V // R a p}, Fintype.card (W3Tail R p.val b) := by
  rw [Fintype.card_congr (actual_w4_split R a b),Fintype.card_sigma]

#print axioms actual_red_w3_mu
#print axioms actual_w4_as_first_sum
end R39DoubleLedger

