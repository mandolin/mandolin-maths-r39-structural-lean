module
public import R39DoubleAuxQ1
public import R39DoubleMissing
public import R39DoubleSupportSum
public import R39P5ActualLedger
@[expose] public section


open scoped BigOperators
namespace R39DoubleLedger
open R39SelectedRoot R39P56Root R39P56Support R39P56Singleton
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_p5_capacity_parts (u v : V) (C : ActualP5Capacity R u v)
    (sym : ∀ a b, R a b ↔ R b a) (irr : ∀ a, ¬R a a)
    (tri : ∀ a b c, R a b → R b c → ¬R c a)
    (h8 : ∀ x, (Finset.univ.filter (R x)).card=8) (huv : R u v)
    (hcap : ∀ a b, a≠b → ¬R a b →
      (Finset.univ.filter (fun x => R a x ∧ R b x)).card≤3) :
    let P := left R u v
    let Z := resid R u C.z
    let L := targets R P Z
    let q := (qSet R u C.z v).card
    let M := P \ L
    let h := ((auxDoubles R P Z).image (R39P56Tags.tag R P)).card
    let w := (missingDoubles R P Z).card
    (doubles R P Z).card=h+(∑ a∈M,(supportSet R P Z a).card)+w ∧
    L.card=4+q ∧ M.card=3-q ∧
      (q=1 → h≤3 ∧ w≤2) ∧ (q=2 → w=0) := by
  classical
  dsimp only
  let P := left R u v
  let Z := resid R u C.z
  let L := targets R P Z
  let q := (qSet R u C.z v).card
  let M := P \ L
  let A := ((auxDoubles R P Z).image (R39P56Tags.tag R P)).card
  let w := (missingDoubles R P Z).card
  have ss : Setup R P Z C.z := C.setup
  have O := actual_doubles_exact_partition R ss
  rw [support_image_card] at O
  have LX : L.card=4+q := by
    rw [actual_target_count R ss]
    have HH := actual_X_count_split R u C.z v
    rw [actual_p5_capacity_T_four R u v C] at HH
    exact HH
  have Lsub : L⊆P := Finset.filter_subset _ _
  have MC : M.card=3-q := by rw [Finset.card_sdiff_of_subset Lsub,ss.p7,LX]; omega
  refine ⟨O,LX,MC,?_,?_⟩
  · intro q1
    have hq1 : (qSet R u C.z v).card=1 := q1
    obtain ⟨r,hq⟩ := Finset.card_eq_one.mp hq1
    have hT := (actual_single_root_T_exact R u C.z v C.roots.1 sym tri h8 huv C.roots.2.2.1).2
    exact ⟨actual_q1_aux_le_three R u C.z v r ss hT huv hq hcap,
      (missing_card_le_two R ss (by change M.card≤2; omega)).trans (by change M.card≤2; omega)⟩
  · intro q2
    exact missing_none_of_fewer_two R (P:=P) (Z:=Z) (by change M.card<2; omega)

#print axioms actual_p5_capacity_parts
end R39DoubleLedger

