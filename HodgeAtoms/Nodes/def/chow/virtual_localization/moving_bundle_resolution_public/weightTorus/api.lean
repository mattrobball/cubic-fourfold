module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution_public.weightTorus
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution_public.weightTorus

/-!
# The descent isomorphism of a moving presentation of the restricted obstruction complex
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- The descent isomorphism of a moving presentation, read on the pullback of the obstruction
complex, is the one of the presentation. -/
theorem MovingTwoTermPresentation.restrictedDescentIso_eq {k : Type u} [Field k]
    (D : TorusObstructionFixedData k)
    (R : MovingTwoTermPresentation D.inclusion.stack D.inclusion.isDM D.restrictedComplex) :
    R.restrictedDescentIso D = D.restrictedComplex_spec ▸ R.descent.descentIso := by
  rfl

end HodgeAtoms
