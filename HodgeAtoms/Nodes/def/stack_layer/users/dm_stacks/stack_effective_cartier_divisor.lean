module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual

@[expose] public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- An effective Cartier divisor `D` on a Deligne–Mumford stack `X` (in the sense of Stacks,
Tag 01WR, on the small étale site of `X`): an ideal sheaf `I_D ⊆ O_X`, that is a monomorphism of
sheaves of `O_X`-modules into `O_X`, which is an invertible `O_X`-module. The Deligne–Mumford
hypothesis (an étale surjective atlas from a scheme, Tag 03YO) is what makes the small étale site
capture divisor ideals and line bundles; on an arbitrary stack in groupoids it need not (for
`B G_m × A¹` the small étale site has no nonempty representable charts, so the divisor `t = 0` is
invisible there). -/
@[blueprint "stack_effective_cartier_divisor"]
structure StackEffectiveCartierDivisor (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X) where
  /-- The ideal sheaf `I_D`. -/
  ideal : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
  /-- Its inclusion into the structure sheaf. -/
  inclusion : ideal ⟶ SheafOfModules.unit _
  mono_inclusion : Mono inclusion
  isInvertible_ideal : TauCeti.SheafOfModules.IsInvertible.{u + 1}
    (R := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) ideal

end HodgeAtoms.Stack
