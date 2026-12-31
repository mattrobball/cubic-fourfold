module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_conormal_bridge
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_conormal_bridge

public noncomputable section

namespace HodgeAtoms

universe u

/-- `firstOrderIdeal I` is the image of `I` under the quotient map `B → B ⧸ I ^ 2`. -/
theorem firstOrderIdeal_eq_map {B : Type u} [CommRing B] (I : Ideal B) :
    firstOrderIdeal I = I.map (Ideal.Quotient.mk (I ^ 2)) := by
  rfl

end HodgeAtoms
