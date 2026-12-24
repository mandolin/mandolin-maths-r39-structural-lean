module
public import R39FiveAdj
public import R39PinnedFinsetSort
@[expose] public section


open scoped BigOperators
namespace R39FiveShapes

theorem encoded_card (f : Fin 10 → Bool) :
    (bitEdges (encode f).val).length=(Finset.univ.filter (fun k => f k=true)).card := by
  unfold bitEdges
  rw [List.length_filterMap_eq_countP,List.countP_eq_length_filter]
  simp only [encode_test]
  have hu : (List.finRange 10).toFinset=Finset.univ := by ext i; simp
  rw [←List.toFinset_card_of_nodup ((List.nodup_finRange 10).filter _),List.toFinset_filter,hu]
  apply congrArg Finset.card
  ext k
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  cases h : f k <;> simp [h]

theorem actual_encoded_card {W : Type} [LinearOrder W]
    (E : W → W → Prop) [DecidableRel E] (S : Finset W) (hs : S.card=5) :
    let o := S.orderIsoOfFin hs
    let f := fun k : Fin 10 => decide (E (o (edgeTag k).1).val (o (edgeTag k).2).val)
    (bitEdges (encode f).val).length=R39P56RootEntry.edgeCount E S := by
  classical
  dsimp only
  let o := S.orderIsoOfFin hs
  let f := fun k : Fin 10 => decide (E (o (edgeTag k).1).val (o (edgeTag k).2).val)
  let em : Fin 10 ↪ W × W := ⟨fun k => ((o (edgeTag k).1).val,(o (edgeTag k).2).val), by
    intro i j h
    apply tag_unique i j
    exact Prod.ext (o.injective (Subtype.ext (congrArg Prod.fst h))) (o.injective (Subtype.ext (congrArg Prod.snd h)))⟩
  let T := (S ×ˢ S).filter (fun p : W×W => p.1<p.2 ∧ E p.1 p.2)
  have hT : (Finset.univ.filter (fun k => f k=true)).map em = T := by
    ext p
    rcases p with ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨k,hk,hxy⟩ := Finset.mem_map.mp h
      change ((o (edgeTag k).1).val,(o (edgeTag k).2).val)=(x,y) at hxy
      injection hxy with A B
      have H : E (o (edgeTag k).1).val (o (edgeTag k).2).val := by
        simpa [f] using (Finset.mem_filter.mp hk).2
      subst x; subst y
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(o _).property,(o _).property⟩,
        o.strictMono (tag_sorted k),H⟩
    · intro h
      obtain ⟨hm,hl,hE⟩ := Finset.mem_filter.mp h
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hm
      let i := o.symm ⟨x,hx⟩
      let j := o.symm ⟨y,hy⟩
      have ox : (o i).val=x := congrArg Subtype.val (o.apply_symm_apply ⟨x,hx⟩)
      have oy : (o j).val=y := congrArg Subtype.val (o.apply_symm_apply ⟨y,hy⟩)
      have hi : i<j := o.lt_iff_lt.mp (show (o i).val < (o j).val by rwa [ox,oy])
      obtain ⟨k,hk⟩ := tag_covers i j hi
      refine Finset.mem_map.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
      · simpa [f,hk,ox,oy] using hE
      · exact Prod.ext (by change (o (edgeTag k).1).val=x; simpa only [hk] using ox)
          (by change (o (edgeTag k).2).val=y; simpa only [hk] using oy)
  change (bitEdges (encode f).val).length=_
  rw [encoded_card,←Finset.card_map em,hT]
  unfold T R39P56RootEntry.edgeCount
  rw [Finset.card_filter,Finset.sum_product]

#print axioms actual_encoded_card
end R39FiveShapes

