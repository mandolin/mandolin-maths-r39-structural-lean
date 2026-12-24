module
public import R39Q2TenActualBind
@[expose] public section

namespace R39DoubleLedger
open scoped Classical
open R39P56Tags R39P56Support R39P56Root R39P56Singleton R39SelectedRoot
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_ten_template_symm (W A B L : Finset V) (rs sr ss : Bool)
    (h : R39ActualTenDouble.Template W A B L rs sr ss) :
    R39ActualTenDouble.Template W B A L rs ss sr := by
  rcases h with ⟨h0,ha,hb,hi,h⟩|⟨h0,hl,h⟩
  · left
    refine ⟨h0,hb,ha,by rwa [Finset.inter_comm],?_⟩
    rcases h with ⟨h1,h2,hL⟩|⟨h1,h2,hL,hd⟩
    · exact Or.inl ⟨h2,h1,hL⟩
    · exact Or.inr ⟨h2,h1,hL,by rwa [Finset.inter_comm]⟩
  · exact Or.inr ⟨h0,hl,h.elim (fun H => Or.inr ⟨H.2.1,H.1,H.2.2.2,H.2.2.1⟩)
     (fun H => Or.inl ⟨H.2.1,H.1,H.2.2.2,H.2.2.1⟩)⟩

theorem actual_ten_template_has_supported_leaf (W A B L : Finset V) (rs sr ss : Bool)
    (hW : W.card=4) (hA : A⊆W) (hL : L⊆W)
    (h : R39ActualTenDouble.Template W A B L rs sr ss) (H : sr=true) : (A∩L).Nonempty := by
  rcases h with ⟨h0,ha,hb,hi,h⟩|⟨h0,hl,h⟩
  · rcases h with ⟨h1,h2,hL⟩|⟨h1,h2,hl,hd⟩
    · simp_all
    · apply Finset.card_pos.mp
      have hc := Finset.card_union_add_card_inter A L
      have h4 : (A∪L).card≤4 := hW ▸ Finset.card_le_card (Finset.union_subset hA hL)
      omega
  · rw [hl,Finset.inter_eq_left.mpr hA]
    rcases h with ⟨_,_,ha,_⟩|⟨hf,_,_,_⟩
    · exact Finset.card_pos.mp (by omega)
    · simp_all

theorem actual_ten_T_center_impossible (u z v r p q m y : V)
    (S : Setup R (left R u v) (resid R u z) z)
    (hW : (q2Leaves R u z v).card=4)
    (hT : ∀ x∈block R u z v, ∀ y∈block R u z v, ¬R x y)
    (hm : m∉targets R (left R u v) (resid R u z))
    (hr : r∈qSet R u z v) (tR : tag R (left R u v) r={p})
    (hy : y∈block R u z v) (ty : tag R (left R u v) y={m,p})
    (rs sr ss : Bool)
    (ht : R39ActualTenDouble.Template (q2Leaves R u z v)
      (q2Wings R u z v p) (q2Wings R u z v q)
      (q2LeafSupport R u z v m) rs sr ss) (tr : sr=true) : False := by
  classical
  let P := left R u v
  let Z := resid R u z
  have A : q2Wings R u z v p⊆q2Leaves R u z v := fun x hx => ((mem_q2Wings R u z v p x).mp hx).1
  have L : q2LeafSupport R u z v m⊆q2Leaves R u z v := Finset.filter_subset _ _
  obtain ⟨x,hx⟩ := actual_ten_template_has_supported_leaf _ _ _ _ _ _ _ hW A L ht tr
  obtain ⟨hxT,hxz,tx,hSupport⟩ := q2_leaf_support_data R u z v m x (Finset.mem_inter.mp hx).2
  let a := q2LeafTag R P x
  have hWing : HasDouble R P Z p a := ((mem_q2Wings R u z v p x).mp (Finset.mem_inter.mp hx).1).2
  obtain ⟨d,hdz,td⟩ := hWing
  obtain ⟨s,hsz,ts⟩ := hSupport
  have hyz := (Finset.mem_filter.mp hy).1
  have ma : m≠a := by
    intro E
    have H : a∈tag R P x := by rw [tx]; exact Finset.mem_singleton_self _
    exact hm (E.symm ▸ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp H).1,x,hxz,tx⟩)
  have hrz := (Finset.mem_filter.mp hr).1
  have hp : p∈targets R P Z := by
    have H : p∈tag R P r := by change p∈tag R (left R u v) r; simp [tR]
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp H).1,r,hrz,tR⟩
  have mp : m≠p := fun h => hm (h.symm ▸ hp)
  have pa : p≠a := by
    intro E
    have rx := real_singleton_tag_injective R S r x p hrz hxz tR
      (tx.trans (congrArg (fun v : V => ({v}:Finset V)) E.symm))
    exact (Finset.mem_filter.mp hr).2.1 (rx.symm ▸ (Finset.mem_filter.mp hxT).2)

  have h4 : ({x,y,d,s}:Finset V).card=4 := by
    change tag R P y={m,p} at ty
    change tag R P x={a} at tx
    change tag R P d={p,a} at td
    change tag R P s={m,a} at ts
    apply card_four_of_tag_distinct R P
    all_goals simp only [tx,ty,td,ts]
    · exact singleton_ne_pair _ _ _ mp
    · exact singleton_ne_pair _ _ _ pa
    · exact singleton_ne_pair _ _ _ ma
    · intro E
      have H : m∈({p,a}:Finset V) := E ▸ (by simp : m∈({m,p}:Finset V))
      simpa [mp,ma] using H
    · exact fixed_pair_ne _ _ _ mp.symm pa
    · intro E
      have H : m∈({p,a}:Finset V) := E.symm ▸ (by simp : m∈({m,a}:Finset V))
      simpa [mp,ma] using H
  exact hT x hxT y hy (actual_copy_support R S x d s y a p m hxz hdz hsz hyz h4 tx
    (td.trans (Finset.pair_comm _ _)) ts ty)

#print axioms actual_ten_template_symm
#print axioms actual_ten_T_center_impossible
end R39DoubleLedger



