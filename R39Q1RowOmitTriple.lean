module
public import R39Q1TripleRow
@[expose] public section


namespace R39DoubleLedger
open R39P56Tags R39P56Support R39P56Root
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem full_five_support_omits_triple {P Z : Finset V} (b w : V)
    (hRow : (Z.filter (R b)).card≤6)
    (sym : ∀ a b, R a b ↔ R b a)
    (L5 : (targets R P Z).card=5)
    (bL : b∉targets R P Z)
    (full : supportSet R P Z b=targets R P Z)
    (hw : w∈missingDoubles R P Z) (hb : b∈tag R P w)
    (x : V) (hx : x∈Z) (hx3 : (tag R P x).card=3) :
    b∉tag R P x := by
  classical
  intro hbx
  let L := targets R P Z
  let B := Z.filter (R b)
  have chooseD (p : {p : V // p∈L}) : ∃ y, y∈Z ∧ tag R P y={b,p.val} := by
    have H : p.val∈supportSet R P Z b := full.symm ▸ p.property
    exact (Finset.mem_filter.mp H).2
  choose f hf ht using chooseD
  have pe (p : {p : V // p∈L}) : p.val≠b := fun h => bL (h ▸ p.property)
  let g : {p : V // p∈L} ↪ V := ⟨f,by
    intro p q he
    apply Subtype.ext
    have hh : p.val∈tag R P (f q) := by rw [←he,ht]; simp
    rw [ht] at hh
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    exact hh.elim (fun h => (pe p h).elim) id⟩
  let F := Finset.univ.map g
  have hF : F.card=5 := by rw [Finset.card_map,Finset.card_univ,Fintype.card_coe]; exact L5
  have fx (y : V) (hy : y∈F) : y∈Z ∧ ∃ p∈L, tag R P y={b,p} := by
    obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp hy
    exact ⟨hf p,p.val,p.property,ht p⟩
  have wNot : w∉F := by
    intro H
    obtain ⟨_,p,hp,ht⟩ := fx w H
    exact (Finset.mem_filter.mp hw).2 ⟨p,hp,by simp [ht]⟩
  have xNot : x∉F := by
    intro H
    obtain ⟨_,p,hp,ht⟩ := fx x H
    have hn : b≠p := fun h => bL (h.symm ▸ hp)
    rw [ht,Finset.card_pair hn] at hx3
    omega
  have wx : w≠x := by
    intro H
    subst w
    have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
    omega
  have seven : (insert w (insert x F)).card=7 := by
    rw [Finset.card_insert_of_notMem (by simp [wx,wNot]),Finset.card_insert_of_notMem xNot,hF]
  have HS : insert w (insert x F)⊆B := by
    intro y hy
    simp only [Finset.mem_insert] at hy
    have HH (y : V) (hy : y∈Z) (ht : b∈tag R P y) : y∈B :=
      Finset.mem_filter.mpr ⟨hy,(sym _ _).mp (Finset.mem_filter.mp ht).2⟩
    rcases hy with h|h|h
    · subst y; exact HH _ (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1 hb
    · subst y; exact HH _ hx hbx
    · obtain ⟨hy,p,_,ht⟩ := fx _ h
      exact HH _ hy (by simp [ht])
  have hh := Finset.card_le_card HS
  change B.card≤6 at hRow
  omega

#print axioms full_five_support_omits_triple
end R39DoubleLedger
