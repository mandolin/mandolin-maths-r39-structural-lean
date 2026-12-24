module
public import R39P5End
public import R39Q2SupportedWings
@[expose] public section

namespace R39DoubleLedger
open R39P56Tags R39P56Support
variable {V : Type} [Fintype V] [LinearOrder V]
variable (R : V → V → Prop) [DecidableRel R]

theorem actual_p5_force_endpoint_hit {P Z : Finset V} {beta : V}
    (S : Setup R P Z beta) (T : Finset V)
    (hT : ∀ x∈T, ∀ y∈T, ¬R x y)
    (r l x y p k a : V)
    (hr : r∈Z) (hl : l∈Z) (hx : x∈Z) (hy : y∈Z)
    (hlT : l∈T) (hxT : x∈T) (black : ¬R r l)
    (tr : tag R P r={p}) (tl : tag R P l={k})
    (tx : tag R P x={a,p}) (ty : tag R P y={a,k})
    (npk : p≠k) (nap : a≠p) (nak : a≠k) :
    R r y := by
  have h4 : ({r,y,l,x}:Finset V).card=4 := by
    apply card_four_of_tag_distinct R P <;> simp only [tr,tl,tx,ty]
    · exact singleton_ne_pair _ _ _ nak
    · simp [npk]
    · exact singleton_ne_pair _ _ _ nap
    · exact (singleton_ne_pair _ _ _ nak).symm
    · exact (fixed_pair_ne _ _ _ nap.symm npk).symm
    · exact singleton_ne_pair _ _ _ nap
  exact R39P5End.actual_p5_endpoint_force_hit R S T hT r l x y p k a hr hl hx hy hlT hxT h4 black tr tl
    (tx.trans (Finset.pair_comm _ _)) (ty.trans (Finset.pair_comm _ _))

#print axioms actual_p5_force_endpoint_hit
end R39DoubleLedger
