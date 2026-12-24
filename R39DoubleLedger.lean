module
public import R39P56Support
@[expose] public section


namespace R39DoubleLedger
open R39P56Tags R39P56Support
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem double_tag_unique_given_single {P Z : Finset V} {beta : V} (S : Setup R P Z beta)
    (x y z p q : V) (hx : x∈Z) (hy : y∈Z) (hz : z∈Z) (hpq : p≠q)
    (tx : tag R P x={p}) (ty : tag R P y={p,q}) (tz : tag R P z={p,q}) : y=z := by
  have ne (v : V) (tv : tag R P v={p,q}) : x≠v := by
    intro hh
    subst v
    have H := congrArg Finset.card (tx.symm.trans tv)
    rw [Finset.card_singleton,Finset.card_pair hpq] at H
    omega
  have dis (a : V) (ha : a∈Z) : a∉P := Finset.disjoint_left.mp S.disj ha
  have neq (a : V) (ha : a∈Z) : beta≠a := fun hh => S.betaZ (hh.symm ▸ ha)
  have bl (a : V) (ha : a∈Z) : ¬R beta a := S.betaBlack a (Finset.mem_union_left _ ha)
  exact actual_support_double_unique R beta x y z P p q S.sym S.irr S.tri S.h9 S.p7 S.pBlack
    (dis _ hx) (dis _ hy) (dis _ hz) (ne _ ty) (ne _ tz) S.betaP
    (neq _ hx) (neq _ hy) (neq _ hz) (fun a ha => S.betaBlack a (Finset.mem_union_right _ ha))
    ⟨bl _ hx,bl _ hy,bl _ hz⟩ tx ty tz

def targets (P Z : Finset V) : Finset V :=
  P.filter (fun p => ∃ x∈Z, tag R P x={p})

def doubles (P Z : Finset V) := Z.filter (fun x => (tag R P x).card=2)
def hasKnown (P Z : Finset V) (x : V) : Prop := ∃ p∈targets R P Z, p∈tag R P x
instance (P Z : Finset V) : DecidablePred (hasKnown R P Z) := fun x => by unfold hasKnown; infer_instance
def knownDoubles (P Z : Finset V) := (doubles R P Z).filter (hasKnown R P Z)
def missingDoubles (P Z : Finset V) := (doubles R P Z).filter (fun x => ¬hasKnown R P Z x)
def auxDoubles (P Z : Finset V) :=
  (knownDoubles R P Z).filter (fun x => tag R P x ⊆ targets R P Z)
def supportDoubles (P Z : Finset V) :=
  (knownDoubles R P Z).filter (fun x => ¬tag R P x ⊆ targets R P Z)

theorem actual_tag_inj_on_known {P Z : Finset V} {beta : V} (S : Setup R P Z beta) :
    Set.InjOn (tag R P) (knownDoubles R P Z : Set V) := by
  intro y hy z hz he
  obtain ⟨hy,hk⟩ := Finset.mem_filter.mp hy
  obtain ⟨p,hp,hpy⟩ := hk
  obtain ⟨_,x,hx,htx⟩ := Finset.mem_filter.mp hp
  have hyc := (Finset.mem_filter.mp hy).2
  obtain ⟨a,b,hab,habtag⟩ := Finset.card_eq_two.mp hyc
  have eh : p=a ∨ p=b := by simpa [habtag] using hpy
  rcases eh with h|h
  · subst p
    exact double_tag_unique_given_single R S x y z a b hx (Finset.mem_filter.mp hy).1
      (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1 hab htx habtag (he.symm.trans habtag)
  · subst p
    have ht := habtag.trans (Finset.pair_comm a b)
    exact double_tag_unique_given_single R S x y z b a hx (Finset.mem_filter.mp hy).1
      (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1 hab.symm htx ht (he.symm.trans ht)

theorem actual_doubles_exact_partition {P Z : Finset V} {beta : V} (S : Setup R P Z beta) :
    (doubles R P Z).card =
      ((auxDoubles R P Z).image (tag R P)).card+
      ((supportDoubles R P Z).image (tag R P)).card+
      (missingDoubles R P Z).card := by
  have k0 : (knownDoubles R P Z).card+(missingDoubles R P Z).card=(doubles R P Z).card :=
    Finset.card_filter_add_card_filter_not _
  have k1 : (auxDoubles R P Z).card+(supportDoubles R P Z).card=(knownDoubles R P Z).card :=
    Finset.card_filter_add_card_filter_not _
  have hh := actual_tag_inj_on_known R S
  have hA : ((auxDoubles R P Z).image (tag R P)).card=(auxDoubles R P Z).card :=
    Finset.card_image_iff.mpr (fun _ hx _ hy h => hh (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 h)
  have hB : ((supportDoubles R P Z).image (tag R P)).card=(supportDoubles R P Z).card :=
    Finset.card_image_iff.mpr (fun _ hx _ hy h => hh (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 h)
  omega

#print axioms actual_tag_inj_on_known
#print axioms actual_doubles_exact_partition
end R39DoubleLedger
