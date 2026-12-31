module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.equivariant_fixed_component_data

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false




namespace EquivariantFixedComponentData

variable {k : Type} [Field k] {r : ℕ} (D : EquivariantFixedComponentData k r)




/-- The component with the trivial action of the split torus of rank `r`. -/
def fixedEquivariantStack : AffineEquivariantDMStack k r :=
  ⟨D.inclusion.stack, trivialCoherentAction (yonedaGrp.obj
    (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r)))) D.inclusion.stack.val,
    D.inclusion.isDM⟩


end EquivariantFixedComponentData

end HodgeAtoms
