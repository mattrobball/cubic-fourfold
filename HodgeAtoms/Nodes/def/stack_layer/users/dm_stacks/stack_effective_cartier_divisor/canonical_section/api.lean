module

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.stack_effective_cartier_divisor.canonical_section
import all HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.stack_effective_cartier_divisor.canonical_section

public section

open CategoryTheory MonoidalCategory MonoidalClosed TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- Unfolding equation: the canonical section `s_D` is `curry ((ρ_ I_D).hom ≫ I_D` inclusion`)`,
the transpose of the inclusion `I_D ⟶ O_X`. -/
theorem StackEffectiveCartierDivisor.canonicalSection_eq_curry {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (D : StackEffectiveCartierDivisor X hX) :
    letI := etaleSite_hasPullbacks X.toSchPseudofunctor
    StackEffectiveCartierDivisor.canonicalSection hX D =
      curry ((ρ_ D.ideal).hom ≫ D.inclusion) := by
  rfl

end HodgeAtoms.Stack
