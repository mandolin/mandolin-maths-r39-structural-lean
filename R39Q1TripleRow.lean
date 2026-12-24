module
public import R39Q1FullBoth
@[expose] public section


namespace R39DoubleLedger
open R39P56Tags R39P56Support R39P56Root R39P56Rows R39Appendix
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_left_residual_row_le_six (u z v p : V)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h9 : ∀ f : Fin 9 ↪ V, ∃ i j, i≠j ∧ R (f i) (f j))
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8)
    (huv : R u v) (hzv : R z v) (huz : ¬R u z)
    (uniq : ∀ x, R u x → R z x → x=v) (hp : p∈left R u v) :
    ((resid R u z).filter (R p)).card≤6 := by
  classical
  let Q := right R z v
  have hup := (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2
  have hpv := (Finset.mem_erase.mp hp).1
  have hQ (x : V) (hx : x∈Q) : x≠v ∧ R z x :=
    ⟨(Finset.mem_erase.mp hx).1,(Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2⟩
  have hpQ : p∉Q := fun H => hpv (uniq _ hup (hQ _ H).2)
  have hvQ : v∉Q := fun H => (hQ _ H).1 rfl
  have hPQ (x : V) (hx : x∈Q) : ¬R v x := fun H => tri _ _ _ hzv H ((sym _ _).mp (hQ _ hx).2)
  have hvp : ¬R v p := fun H => tri _ _ _ huv H ((sym _ _).mp hup)
  have qPos : 0<(Q.filter (R p)).card := by
    by_contra H
    have eq : Q.filter (R p)=∅ := Finset.card_eq_zero.mp (by omega)
    have qBlack (x : V) (hx : x∈Q) (y : V) (hy : y∈Q) : ¬R x y :=
      fun E => tri _ _ _ (hQ _ hx).2 E ((sym _ _).mp (hQ _ hy).2)
    have pqB (x : V) (hx : x∈Q) : ¬R p x := by
      intro H
      have hx' : x∈Q.filter (R p) := Finset.mem_filter.mpr ⟨hx,H⟩
      rw [eq] at hx'
      exact Finset.notMem_empty x hx'
    have qC := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hzv⟩)
    change Q.card+1=_ at qC
    rw [h8 z] at qC
    have np : p∉insert v Q := by simp [hpv,hpQ]
    have nine : (insert p (insert v Q)).card=9 := by
      rw [Finset.card_insert_of_notMem np,Finset.card_insert_of_notMem hvQ]
      omega
    apply no_nine_finset R h9 _ nine
    intro a ha b hb
    simp only [Finset.mem_insert] at ha hb
    rcases ha with rfl|rfl|ha <;> rcases hb with rfl|rfl|hb
    · exact irr _
    · exact fun E => hvp ((sym _ _).mp E)
    · exact pqB _ hb
    · exact hvp
    · exact irr _
    · exact hPQ _ hb
    · exact fun E => pqB _ ha ((sym _ _).mp E)
    · exact fun E => hPQ _ ha ((sym _ _).mp E)
    · exact qBlack _ ha _ hb
  have ledger := left_actual_row R u z v p sym tri (h8 p) huv huz uniq hp
  change (Q.filter (R p)).card+((resid R u z).filter (R p)).card=7 at ledger
  omega

theorem actual_triple_not_all_T_single_targets {P Z : Finset V} {beta : V}
    (S : Setup R P Z beta) (T : Finset V) (Tsub : T⊆Z)
    (TBlack : ∀ x∈T, ∀ y∈T, ¬R x y)
    (w : V) (hw : w∈Z) (h3 : (tag R P w).card=3) :
    ¬(∀ p∈tag R P w, ∃ x∈T, tag R P x={p}) := by
  classical
  intro H
  let A := tag R P w
  have HC : A.card=3 := h3
  obtain ⟨f,hf⟩ : ∃ f : V → V, ∀ p∈A, f p∈T ∧ tag R P (f p)={p} := by
    have E (p : V) : ∃ x, p∈A → x∈T ∧ tag R P x={p} := by
      by_cases hp : p∈A
      · obtain ⟨x,hx,ht⟩ := H p hp
        exact ⟨x,fun _ => ⟨hx,ht⟩⟩
      · exact ⟨w,fun hp' => (hp hp').elim⟩
    choose f hf using E
    exact ⟨f,hf⟩
  let F := A.image f
  have hF : ∀ x∈F, x∈T ∧ ∃ p∈A, tag R P x={p} := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨(hf p hp).1,p,hp,(hf p hp).2⟩
  have hFinj : Set.InjOn f (A:Set V) := by
    intro p hp q hq heq
    have E := (hf p hp).2
    rw [heq,(hf q hq).2] at E
    exact (Finset.singleton_inj.mp E).symm
  have K : F.card=3 := (Finset.card_image_iff.mpr hFinj).trans HC
  have hnot : w∉F := by
    intro H
    obtain ⟨p,_,ht⟩ := (hF w H).2
    rw [ht,Finset.card_singleton] at h3
    omega
  have h4 : (insert w F).card=4 := by rw [Finset.card_insert_of_notMem hnot,K]
  have hRed (x : V) (hx : x∈F) : ¬R w x := by
    obtain ⟨p,hp,ht⟩ := (hF x hx).2
    exact shared_tag_black R P w x p S.sym S.tri hp (by simp [ht])
  have K := actual_forces_deficit_edge R S (insert w F) A w w
    (by intro x hx; rcases Finset.mem_insert.mp hx with hh|hh
        · exact hh.symm ▸ hw
        · exact Tsub (hF x hh).1)
    (by intro x hx; rcases Finset.mem_insert.mp hx with hh|hh
        · subst x; exact Finset.Subset.rfl
        · obtain ⟨p,hp,ht⟩ := (hF x hh).2; rw [ht]; simpa using hp)
    (by omega)
    (by intro x hx y hy H
        rcases Finset.mem_insert.mp hx with hh|hh <;> rcases Finset.mem_insert.mp hy with hh'|hh'
        · subst x; subst y; exact Or.inl ⟨rfl,rfl⟩
        · subst x; exact (hRed _ hh' H).elim
        · subst y; exact (hRed _ hh ((S.sym _ _).mp H)).elim
        · exact (TBlack _ (hF _ hh).1 _ (hF _ hh').1 H).elim)
  exact S.irr _ K

#print axioms actual_left_residual_row_le_six
#print axioms actual_triple_not_all_T_single_targets
end R39DoubleLedger
