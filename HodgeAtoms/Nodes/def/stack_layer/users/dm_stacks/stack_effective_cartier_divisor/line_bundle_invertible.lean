module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.stack_effective_cartier_divisor.line_bundle

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- The sheaf `O_X(D)` of an effective Cartier divisor is invertible. -/
@[blueprint "stack_effective_cartier_divisor_line_bundle_invertible"]
theorem StackEffectiveCartierDivisor.isInvertible_lineBundle {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (D : StackEffectiveCartierDivisor X hX) :
    TauCeti.SheafOfModules.IsInvertible.{u + 1}
      (R := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
      (StackEffectiveCartierDivisor.lineBundle hX D) := by
  letI := etaleSite_hasPullbacks X.toSchPseudofunctor
  haveI := D.isInvertible_ideal
  exact SheafOfModules.IsInvertible.dual D.ideal

end HodgeAtoms.Stack
