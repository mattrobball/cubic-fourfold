module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.linear_picard_site_equivalence

public section

open CategoryTheory Opposite Bicategory

namespace HodgeAtoms.Stack

/-- Fibre data for comparing the scalar action on a base change with
the action at the image point. The arrow equalities allow for the
different presentations of the source and target objects. -/
structure ChartScalarReindex {C D : Type*} [Category* C] [Category* D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (g : C ⥤ D) (R : Sheaf J CommRingCat.{1}) (O : Sheaf K CommRingCat.{1})
    (ρ : R.obj ⟶ g.op ⋙ O.obj)
    (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat) (L : StructureSheafLinearPicardStack K O P)
    (M : StructureSheafLinearPicardStack J R (g.op.toPseudofunctor.comp P)) : Prop where
  scalar (c : C) (s : R.obj.obj (op c)) :
    M.scalar c s = L.scalar (g.obj c) ((ρ.app (op c)).hom s)
  monoidal (c : C) : M.monoidal c = L.monoidal (g.obj c)
  zero (c : C) (x : P.obj ⟨op (g.obj c)⟩) :
    HEq ((M.scalarZero c).hom.app x) ((L.scalarZero (g.obj c)).hom.app x)
  mul (c : C) (s t : R.obj.obj (op c)) (x : P.obj ⟨op (g.obj c)⟩) :
    HEq ((M.scalarMul c s t).hom.app x)
      ((L.scalarMul (g.obj c) ((ρ.app (op c)).hom s) ((ρ.app (op c)).hom t)).hom.app x)
  restrict {c d : C} (f : d ⟶ c) (s : R.obj.obj (op c)) (x : P.obj ⟨op (g.obj c)⟩) :
    HEq ((M.scalarRestriction f s).hom.app x)
      ((L.scalarRestriction (g.map f) ((ρ.app (op c)).hom s)).hom.app x)

end HodgeAtoms.Stack
