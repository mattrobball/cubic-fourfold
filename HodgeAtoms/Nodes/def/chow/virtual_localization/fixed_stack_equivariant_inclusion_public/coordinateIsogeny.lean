module

public meta import HodgeAtoms.Blueprint.Attr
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






/-- The isogeny in the coordinates used for the characters. -/
def coordinateIsogeny : StackInGroupoids.Hom
    (schemeStack (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin 1))).X.left)
    (schemeStack D.torus.val.X.left) :=
  schemeStackMap ((splitTorusOverSpecIso k (ULift.{u} (Fin 1))).hom ≫ D.isogeny).hom.hom.left





end TorusObstructionFixedData

end HodgeAtoms
