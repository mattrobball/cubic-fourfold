module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.stack_effective_cartier_divisor.line_bundle

public noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- The canonical section `s_D : O_X ⟶ O_X(D)` of an effective Cartier divisor: the transpose of
the inclusion `I_D ⟶ O_X`, i.e. the section `1` of `Hom(I_D, O_X)`. -/
@[blueprint "stack_effective_cartier_divisor_canonical_section"]
def StackEffectiveCartierDivisor.canonicalSection {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (D : StackEffectiveCartierDivisor X hX) :
    SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) ⟶
      StackEffectiveCartierDivisor.lineBundle hX D :=
  letI := etaleSite_hasPullbacks X.toSchPseudofunctor
  curry ((ρ_ D.ideal).hom ≫ D.inclusion)

end HodgeAtoms.Stack
