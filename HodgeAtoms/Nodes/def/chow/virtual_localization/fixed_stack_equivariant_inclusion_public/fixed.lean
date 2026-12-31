module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.TorusObstructionFixedData
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false





namespace TorusObstructionFixedData

variable {k : Type u} [Field k] (D : TorusObstructionFixedData k)


/-- The fixed stack `F` with the trivial action of `T'`. -/
abbrev fixed : AffineEquivariantDMStack k 1 :=
  trivialEquivariantDMStack D.inclusion.stack D.inclusion.isDM 1









end TorusObstructionFixedData

end HodgeAtoms
