module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.stack_effective_cartier_divisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual

@[expose] public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- The invertible sheaf `O_X(D)` of an effective Cartier divisor `D` on a Deligne–Mumford stack
`X`: the dual `Hom_{O_X}(I_D, O_X)` of its ideal sheaf (the internal-Hom dual on the small étale
site of `X`, which captures line bundles because `X` has an étale atlas). -/
@[blueprint "stack_effective_cartier_divisor_line_bundle"]
def StackEffectiveCartierDivisor.lineBundle {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (D : StackEffectiveCartierDivisor X hX) :
    SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) :=
  letI := etaleSite_hasPullbacks X.toSchPseudofunctor
  D.ideal.dual

end HodgeAtoms.Stack
