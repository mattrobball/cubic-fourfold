module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.ambient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.fixed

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



/-- The equivariant inclusion `i : F ⟶ X`. -/
abbrev equivariantInclusion : D.fixed.action.action ⟶ D.ambient.action.action :=
  D.inclusion.equivariant








end TorusObstructionFixedData

end HodgeAtoms
