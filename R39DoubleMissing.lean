module
public import R39DoubleLedger
public import R39P6QOneTwo
@[expose] public section


namespace R39DoubleLedger
open R39P56Tags R39P56Support R39SelectedRoot
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_target_count {P Z : Finset V} {beta : V} (S : Setup R P Z beta) :
    (targets R P Z).card=(Z.filter (fun x => (tag R P x).card=1)).card := by
  classical
  let X := Z.filter (fun x => (tag R P x).card=1)
  have H (x : {x : V // x∈X}) : ∃ p : V, tag R P x.val={p} :=
     Finset.card_eq_one.mp (Finset.mem_filter.mp x.property).2
  choose f hf using H
  let b : {x : V // x∈X} ↪ V := ⟨f,by
    intro x y he
    apply Subtype.ext
    exact real_singleton_tag_injective R S x.val y.val (f x) (Finset.mem_filter.mp x.property).1
      (Finset.mem_filter.mp y.property).1 (hf x) ((hf y).trans (congrArg (fun p => ({p}:Finset V)) he.symm))⟩
  have eq : Finset.univ.map b=targets R P Z := by
    ext p
    constructor
    · intro H
      obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp H
      have ht : f x∈tag R P x.val := by simp [hf]
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,x.val,(Finset.mem_filter.mp x.property).1,hf x⟩
    · intro H
      obtain ⟨_,x,hx,ht⟩ := Finset.mem_filter.mp H
      let y : {x : V // x∈X} := ⟨x,Finset.mem_filter.mpr ⟨hx,by simp [ht]⟩⟩
      have fe : f y=p := Finset.singleton_inj.mp ((hf y).symm.trans ht)
      exact Finset.mem_map.mpr ⟨y,Finset.mem_univ _,fe⟩
  rw [←eq,Finset.card_map,Finset.card_univ,Fintype.card_coe]

theorem missing_card_le_two {P Z : Finset V} {beta : V} (S : Setup R P Z beta)
    (cap : (P \ targets R P Z).card≤2) :
    (missingDoubles R P Z).card≤(P \ targets R P Z).card := by
  classical
  let M := P \ targets R P Z
  let F := missingDoubles R P Z
  have FZ : F⊆Z := by
    intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  have ht (x : V) (hx : x∈F) : tag R P x=M := by
    have hs : tag R P x ⊆ M := by
      intro p hp
      apply Finset.mem_sdiff.mpr
      exact ⟨(Finset.mem_filter.mp hp).1,
        fun hh => (Finset.mem_filter.mp hx).2 ⟨p,hh,hp⟩⟩
    apply Finset.eq_of_subset_of_card_le hs
    rw [(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2]
    exact cap
  have hblack (x : V) (hx : x∈F) (y : V) (hy : y∈F) : ¬R x y := by
    have hp : 0<(tag R P x).card := by rw [(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2]; decide
    obtain ⟨p,hp⟩ := Finset.card_pos.mp hp
    exact shared_tag_black R P x y p S.sym S.tri hp (by rwa [ht y hy,←ht x hx])
  have H := actual_label_union_ge R beta F P S.sym (S.irr _) S.h9 S.p7
    (S.disj.mono_left FZ) (fun h => S.betaZ (FZ h)) S.betaP hblack S.pBlack
    (by intro x hx
        rcases Finset.mem_union.mp hx with hh|hh
        · exact S.betaBlack x (Finset.mem_union_left _ (FZ hh))
        · exact S.betaBlack x (Finset.mem_union_right _ hh))
  exact H.trans (Finset.card_le_card (by
    intro p hp
    obtain ⟨x,hx,hp⟩ := Finset.mem_biUnion.mp hp
    rwa [ht x hx] at hp))

theorem missing_none_of_fewer_two {P Z : Finset V}
    (cap : (P \ targets R P Z).card<2) :
    (missingDoubles R P Z).card=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hsub : tag R P x⊆P \ targets R P Z := by
    intro p hp
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hp).1,fun ht => (Finset.mem_filter.mp hx).2 ⟨p,ht,hp⟩⟩
  have hh := Finset.card_le_card hsub
  rw [(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2] at hh
  omega

#print axioms actual_target_count
#print axioms missing_card_le_two
#print axioms missing_none_of_fewer_two
end R39DoubleLedger
