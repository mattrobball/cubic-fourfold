module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.equivariant_fixed_component_data_public.fixedStack

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false




namespace EquivariantFixedComponentData

variable {k : Type} [Field k] {r : ℕ} (D : EquivariantFixedComponentData k r)


/-- The component is a separated Deligne–Mumford stack of finite type. -/
theorem fixedStack_isDM : IsSeparatedDMFiniteType D.fixedStack := D.inclusion.isDM




end EquivariantFixedComponentData

end HodgeAtoms
