module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.equivariant_fixed_component_data

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false




namespace EquivariantFixedComponentData

variable {k : Type} [Field k] {r : ℕ} (D : EquivariantFixedComponentData k r)





/-- The isogeny in the coordinates used for the characters. -/
def coordinateIsogeny : StackInGroupoids.Hom
    (schemeStack (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X.left)
    (schemeStack D.torus.val.X.left) :=
  schemeStackMap ((splitTorusOverSpecIso k (ULift.{0} (Fin r))).hom ≫ D.isogeny).hom.hom.left

end EquivariantFixedComponentData

end HodgeAtoms
