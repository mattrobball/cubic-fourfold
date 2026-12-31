module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack
public import HodgeAtoms.Nodes.def.structure_sheaf_linear_picard_stack

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι forget cartesianLift)

universe vc uc v u w

namespace HodgeAtoms.Stack

variable {C : Type uc} [Category.{vc} C]
  (R : Cᵒᵖ ⥤ CommRingCat.{w})
  (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})

variable {R X}
  {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {O : Sheaf J CommRingCat.{w}}
  (L : StructureSheafLinearPicardStack J O P)

set_option backward.isDefEq.respectTransparency false in
/-- Let `C` be a category, `X` a contravariant category-valued pseudofunctor on `C`,
and `X.CoGrothendieck` its contravariant Grothendieck category. For `T : C`, let
`ι X T` include the fibre `X(T)` into `X.CoGrothendieck`. Given a contravariant
category-valued pseudofunctor `P` on `X.CoGrothendieck` and a fibrewise Picard
structure `L` on `P`, the total fibre over `T` is the contravariant Grothendieck
category of `P` restricted along `ι X T`, as in `totalStack`. For `x : X(T)`,
its zero-section object is `(x, 𝟙)` where `𝟙` is the tensor unit in the fibre of
`P` over the included object `(T, x)` of `X.CoGrothendieck`. -/
def scalarZeroObj {O : Sheaf J CommRingCat.{w}}
    (L : StructureSheafLinearPicardStack J O P) (T : C) (x : X.obj ⟨op T⟩) :
    (totalStack P).obj ⟨op T⟩ :=
  letI := L.monoidal
  ⟨x, MonoidalCategoryStruct.tensorUnit (P.obj ⟨op ((ι X T).obj x)⟩)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The zero-section arrow over `a` has fibre component the unit comparison
of the monoidal restriction along the image of `a` under the fibre inclusion. -/
@[blueprint "scalar_zero_section_data"]
def scalarZeroMap {O : Sheaf J CommRingCat.{w}}
    (L : StructureSheafLinearPicardStack J O P) (T : C)
    {x y : X.obj ⟨op T⟩} (a : x ⟶ y) :
    scalarZeroObj L T x ⟶ scalarZeroObj L T y :=
  letI := L.monoidal
  letI := (L.restrictionMonoidal : ∀ {c d : LocallyDiscrete X.CoGrothendieckᵒᵖ} (f : c ⟶ d),
    (P.map f).toFunctor.Monoidal)
  { base := a
    fiber := Functor.LaxMonoidal.ε (P.map ((ι X T).map a).op.toLoc).toFunctor }

end HodgeAtoms.Stack
