module
public import R39DoubleLedger
@[expose] public section


open scoped BigOperators
namespace R39DoubleLedger
open R39P56Tags R39P56Support
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

noncomputable def supportSet (P Z : Finset V) (a : V) : Finset V := by
  classical
  exact (targets R P Z).filter (fun p => HasDouble R P Z a p)

theorem support_image_card (P Z : Finset V) :
    ((supportDoubles R P Z).image (tag R P)).card =
      ∑ a∈P \ targets R P Z, (supportSet R P Z a).card := by
  classical
  let L := targets R P Z
  let M := P \ L
  let S := (M ×ˢ L).filter (fun x => HasDouble R P Z x.1 x.2)
  let g := fun x : V × V => ({x.1,x.2} : Finset V)
  have inj : Set.InjOn g (S : Set (V×V)) := by
    intro x hx y hy he
    rcases x with ⟨a,p⟩
    rcases y with ⟨b,q⟩
    obtain ⟨⟨ha,hp⟩,_⟩ := Finset.mem_filter.mp hx |>.imp (fun h => Finset.mem_product.mp h) id
    obtain ⟨⟨hb,hq⟩,_⟩ := Finset.mem_filter.mp hy |>.imp (fun h => Finset.mem_product.mp h) id
    have ha' := (Finset.mem_sdiff.mp ha).2
    have hb' := (Finset.mem_sdiff.mp hb).2
    have h1 : a=b := by
      have hh : a∈({b,q}:Finset V) := by
        change ({a,p}:Finset V)={b,q} at he
        rw [←he]
        simp
      rcases Finset.mem_insert.mp hh with h|h
      · exact h
      · exact (ha' ((Finset.mem_singleton.mp h).symm ▸ hq)).elim
    have h2 : p=q := by
      have hh : p∈({b,q}:Finset V) := by
        change ({a,p}:Finset V)={b,q} at he
        rw [←he]
        simp
      rcases Finset.mem_insert.mp hh with h|h
      · exact (hb' (h ▸ hp)).elim
      · exact Finset.mem_singleton.mp h
    exact Prod.ext h1 h2
  have heq : (supportDoubles R P Z).image (tag R P)=S.image g := by
    ext W
    constructor
    · intro hw
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hx,tn⟩ := Finset.mem_filter.mp hx
      obtain ⟨hx,⟨p,hp,hpt⟩⟩ := Finset.mem_filter.mp hx
      obtain ⟨hZ,h2⟩ := Finset.mem_filter.mp hx
      obtain ⟨a,b,_,hab⟩ := Finset.card_eq_two.mp h2
      have hp' : p=a ∨ p=b := by simpa [hab] using hpt
      have H (a p : V) (he : tag R P x={a,p}) (hp : p∈L) :
          ({a,p}:Finset V)∈S.image g := by
        have ha : a∉L := by
          intro ha
          apply tn
          intro z hz
          rw [he] at hz
          simp only [Finset.mem_insert,Finset.mem_singleton] at hz
          rcases hz with rfl|rfl <;> assumption
        have hAp : a∈P := by
          have hh : a∈tag R P x := by simp [he]
          exact (Finset.mem_filter.mp hh).1
        exact Finset.mem_image.mpr ⟨(a,p),Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hAp,ha⟩,hp⟩,x,hZ,he⟩,rfl⟩
      rcases hp' with hh|hh
      · subst p
        have w := H b a (hab.trans (Finset.pair_comm _ _)) hp
        rwa [Finset.pair_comm,←hab] at w
      · subst p
        rw [hab]
        exact H a b hab hp
    · intro hw
      obtain ⟨⟨a,p⟩,ha,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hm,⟨x,hZ,hx⟩⟩ := Finset.mem_filter.mp ha
      obtain ⟨ha,hp⟩ := Finset.mem_product.mp hm
      have han := (Finset.mem_sdiff.mp ha).2
      have hne : a≠p := fun h => han (h.symm ▸ hp)
      refine Finset.mem_image.mpr ⟨x,?_ ,hx⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hZ,by rw [hx,Finset.card_pair hne]⟩,p,hp,by simp [hx]⟩,?_⟩
      intro h
      exact han (h (by simp [hx]))
  rw [heq,Finset.card_image_iff.mpr inj]
  unfold S
  rw [Finset.card_filter,Finset.sum_product]
  exact Finset.sum_congr rfl (fun a _ => by rw [supportSet,Finset.card_filter])

#print axioms support_image_card
end R39DoubleLedger
