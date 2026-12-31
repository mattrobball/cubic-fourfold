module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restrict_action
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.TorusObstructionFixedData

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

/-- The stack `X` with the action of `T'` through `ρ`, as a transparent abbreviation
for the group restriction along the isogeny. -/
abbrev ambient : AffineEquivariantDMStack k 1 :=
  HodgeAtoms.Stack.EquivariantDMStack.restrictGroup D.isogeny D.space










end TorusObstructionFixedData

end HodgeAtoms
