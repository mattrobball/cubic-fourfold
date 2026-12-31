module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_zero_section_functoriality
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_zero_section_naturality_fiber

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

set_option quotPrecheck false

set_option backward.isDefEq.respectTransparency false in
@[blueprint "scalar_zero_section_naturality"]
theorem scalarZeroRestriction_natural {O : Sheaf J CommRingCat.{w}}
    (L : StructureSheafLinearPicardStack J O P) {T T' : C} (f : T' ⟶ T)
    {x y : X.obj ⟨op T⟩} (k : x ⟶ y) :
    ((X.map f.op.toLoc).toFunctor ⋙ scalarZeroApp L T').map k ≫
        (scalarZeroRestrictionApp L f y).hom =
      (scalarZeroRestrictionApp L f x).hom ≫
        (scalarZeroApp L T ⋙ ((totalStack P).map f.op.toLoc).toFunctor).map k := by
  letI := L.monoidal
  letI := (L.restrictionMonoidal : ∀ {c d : LocallyDiscrete X.CoGrothendieckᵒᵖ}
    (f : c ⟶ d), (P.map f).toFunctor.Monoidal)
  have hm2 : (scalarZeroApp L T ⋙ ((totalStack P).map f.op.toLoc).toFunctor).map k =
      totalStackMapHom P f (scalarZeroMap L T k) := by
    with_unfolding_all rfl
  have h1 : (((X.map f.op.toLoc).toFunctor ⋙ scalarZeroApp L T').map k).base =
      (X.map f.op.toLoc).toFunctor.map k := rfl
  have h2 : (scalarZeroRestrictionApp L f y).hom.base = 𝟙 _ := rfl
  have h3 : (scalarZeroRestrictionApp L f x).hom.base = 𝟙 _ := rfl
  have h4 : (totalStackMapHom P f (scalarZeroMap L T k)).base =
      (X.map f.op.toLoc).toFunctor.map k := rfl
  have hbase :
      ((((X.map f.op.toLoc).toFunctor ⋙ scalarZeroApp L T').map k ≫
          (scalarZeroRestrictionApp L f y).hom).base =
        ((scalarZeroRestrictionApp L f x).hom ≫
          (scalarZeroApp L T ⋙ ((totalStack P).map f.op.toLoc).toFunctor).map k).base) := by
    rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, hm2, h1, h2, h3, h4]
    simp
  have hfiber := scalarZeroRestriction_naturality_fiber L f k hbase
  exact Pseudofunctor.CoGrothendieck.Hom.ext _ _ hbase hfiber

set_option backward.isDefEq.respectTransparency false in
def scalarZeroRestriction {O : Sheaf J CommRingCat.{w}}
    (L : StructureSheafLinearPicardStack J O P) {T T' : C} (f : T' ⟶ T) :
    (X.map f.op.toLoc).toFunctor ⋙ scalarZeroApp L T' ≅
      scalarZeroApp L T ⋙ ((totalStack P).map f.op.toLoc).toFunctor :=
  NatIso.ofComponents (scalarZeroRestrictionApp L f)
    (fun k => scalarZeroRestriction_natural L f k)

end HodgeAtoms.Stack
