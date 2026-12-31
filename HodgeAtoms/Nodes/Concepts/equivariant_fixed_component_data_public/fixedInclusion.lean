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



/-- The inclusion of the component in `X`. -/
def fixedInclusion : StackOver.Hom D.fixedStack D.space.toStackOver :=
  coherentActionUnderlyingMap (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r)))
    D.inclusion.stack (trivialCoherentAction _ D.inclusion.stack.val) D.space.stack
    (D.space.action.restrictGroup (yonedaGrp.map D.isogeny)) D.inclusion.equivariant



end EquivariantFixedComponentData

end HodgeAtoms
