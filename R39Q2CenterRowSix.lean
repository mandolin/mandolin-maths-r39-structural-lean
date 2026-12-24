module
public import R39Q2MissingRowSix
@[expose] public section

namespace R39DoubleLedger
open R39P56Tags R39P56Support R39P56Root R39P56Singleton R39SelectedRoot
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_q2_center_row_six (u z v r s p q m w1 w2 : V)
    (S : Setup R (left R u v) (resid R u z) z)
    (hr : r∈qSet R u z v) (hs : s∈qSet R u z v)
    (tr : tag R (left R u v) r={p}) (ts : tag R (left R u v) s={q})
    (npq : p≠q) (hm : m∉targets R (left R u v) (resid R u z))
    (hCenter : HasDouble R (left R u v) (resid R u z) p q)
    (hcases : ((q2Wings R u z v p).card=1 ∧ HasDouble R (left R u v) (resid R u z) m p) ∨
      (q2Wings R u z v p).card=3)
    (h1 : w1∈resid R u z ∧ (tag R (left R u v) w1).card=3 ∧ p∈tag R (left R u v) w1)
    (h2 : w2∈resid R u z ∧ (tag R (left R u v) w2).card=3 ∧ p∈tag R (left R u v) w2)
    (h12 : w1≠w2) (cap : ((resid R u z).filter (R p)).card≤6) :
    ((resid R u z).filter (R p)).card=6 := by
  classical
  let P := left R u v
  let Z := resid R u z
  let A := q2Wings R u z v p
  let f := q2LeafTag R P
  let L := A.image f
  let W : Finset V := {r,w1,w2}
  have data (x : V) (hx : x∈A) :
      x∈block R u z v ∧ x∈Z ∧ tag R P x={f x} ∧ HasDouble R P Z p (f x) := by
    obtain ⟨hx,hd⟩ := (mem_q2Wings R u z v p x).mp hx
    obtain ⟨ht,hc⟩ := Finset.mem_filter.mp hx
    exact ⟨ht,(Finset.mem_filter.mp ht).1,q2LeafTag_eq R hc,hd⟩
  have inj : ∀ a∈A, ∀ b∈A, f a=f b → a=b := by
    intro a ha b hb E
    obtain ⟨_,haz,ta,_⟩ := data a ha
    obtain ⟨_,hbz,tb,_⟩ := data b hb
    exact real_singleton_tag_injective R S a b _ haz hbz ta (tb.trans (congrArg (fun v : V => ({v}:Finset V)) E.symm))
  have lc : L.card=A.card := Finset.card_image_iff.mpr inj
  have absent (x b : V) (hx : x∈qSet R u z v) (tx : tag R P x={b}) : b∉L := by
    intro l
    obtain ⟨y,hy,hyb⟩ := Finset.mem_image.mp l
    obtain ⟨yt,yz,ty,_⟩ := data y hy
    have hEq := real_singleton_tag_injective R S x y b (Finset.mem_filter.mp hx).1 yz tx
      (ty.trans (congrArg (fun v : V => ({v}:Finset V)) hyb))
    exact (Finset.mem_filter.mp hx).2.1 (hEq.symm ▸ (Finset.mem_filter.mp yt).2)
  have mAbsent : m∉L := by
    intro l
    obtain ⟨y,hy,hym⟩ := Finset.mem_image.mp l
    obtain ⟨_,yz,ty,_⟩ := data y hy
    have tM : tag R P y={m} := ty.trans (congrArg (fun v : V => ({v}:Finset V)) hym)
    have H : m∈tag R P y := tM.symm ▸ Finset.mem_singleton_self _
    exact hm (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp H).1,y,yz,tM⟩)
  have mne (x b : V) (hx : x∈qSet R u z v) (tx : tag R P x={b}) : m≠b := by
    intro E
    have H : b∈tag R P x := tx.symm ▸ Finset.mem_singleton_self _
    exact hm (E.symm ▸ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp H).1,x,(Finset.mem_filter.mp hx).1,tx⟩)
  have mp := mne r p hr tr
  have mq := mne s q hs ts
  have J (a : V) (ha : a∈insert q L) : a≠p ∧ HasDouble R P Z p a := by
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact ⟨npq.symm,hCenter⟩
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      exact ⟨fun H => absent r p hr tr (H ▸ Finset.mem_image.mpr ⟨x,hx,rfl⟩),(data x hx).2.2.2⟩
  change tag R P r={p} at tr
  change w1∈Z ∧ (tag R P w1).card=3 ∧ p∈tag R P w1 at h1
  change w2∈Z ∧ (tag R P w2).card=3 ∧ p∈tag R P w2 at h2
  have w_ok (w : V) (hw : w∈W) : w∈Z ∧ p∈tag R P w ∧ (tag R P w).card≠2 := by
    simp only [W,Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl
    · exact ⟨(Finset.mem_filter.mp hr).1,tr.symm ▸ Finset.mem_singleton_self _,by simp [tr]⟩
    · exact ⟨h1.1,h1.2.2,by omega⟩
    · exact ⟨h2.1,h2.2.2,by omega⟩
  have t1 : r≠w1 := fun E => by rw [←E,tr,Finset.card_singleton] at h1; omega
  have t2 : r≠w2 := fun E => by rw [←E,tr,Finset.card_singleton] at h2; omega
  have w3 : W.card=3 := by simp [W,Finset.card_insert_of_notMem,t1,t2,h12]
  have qL : q∉L := absent s q hs ts
  have mL : m∉insert q L := by simp [mq,mAbsent]
  change (Z.filter (R p)).card≤6 at cap
  change (Z.filter (R p)).card=6
  rcases hcases with ⟨hA,hmp⟩|hA
  · have J' : ∀ a∈insert m (insert q L), a≠p ∧ HasDouble R P Z p a := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · obtain ⟨d,hd,td⟩ := hmp
        exact ⟨mp,⟨d,hd,td.trans (Finset.pair_comm _ _)⟩⟩
      · exact J a ha
    have lower := actual_row_lower_by_companions R S p _ W J' w_ok
    change _ ≤ (Z.filter (R p)).card at lower
    rw [Finset.card_insert_of_notMem mL,Finset.card_insert_of_notMem qL,lc,w3] at lower
    change A.card=1 at hA
    omega
  · have lower := actual_row_lower_by_companions R S p _ W J w_ok
    change _ ≤ (Z.filter (R p)).card at lower
    rw [Finset.card_insert_of_notMem qL,lc,w3] at lower
    change A.card=3 at hA
    omega

#print axioms actual_q2_center_row_six
end R39DoubleLedger

