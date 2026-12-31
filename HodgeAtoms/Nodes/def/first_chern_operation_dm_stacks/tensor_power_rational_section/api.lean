module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_power_rational_section
import all HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_power_rational_section

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The pure tensor power of the germ of a representative is the germ of its pure
tensor power representative. -/
theorem tensorPowerRationalSection_mk
    {X : StackInGroupoids.{u}}
    (F : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    (k : ℕ) (r : rationalSectionRepresentative X F) :
    tensorPowerRationalSection F k (rationalSection.mk r) =
      rationalSection.mk (tensorPowerRepresentative F k r) := by
  rw [tensorPowerRationalSection.eq_def]
  exact rationalSection.lift_mk _ _ _

end HodgeAtoms.Stack
