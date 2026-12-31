module


public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.induced_quotient_scalar_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

set_option genInjectivity false in
set_option genSizeOf false in
/-- A presentation of the induced scalar action on one quotient pseudofunctor. -/
structure RelativeConeQuotientScalarActionData {T : Scheme.{u}}
    (F : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1}) where
  locallySmall : ∀ U, LocallySmall.{u} (F.obj U)
  groupoid : letI : ∀ U, LocallySmall.{u} (F.obj U) := locallySmall
    ∀ U : (Over T)ᵒᵖ, IsGroupoid ((Pseudofunctor.shrinkHoms F).obj ⟨U⟩)
  stack : letI : ∀ U, LocallySmall.{u} (F.obj U) := locallySmall
    (Pseudofunctor.shrinkHoms F).IsStack (Scheme.fppfTopology.over T)
  scalars : Sheaf (Scheme.fppfTopology.over T) AddCommGrpCat.{u}
  degreeOne : Sheaf (Scheme.fppfTopology.over T) AddCommGrpCat.{u}
  presentation : scalars ⟶ degreeOne
  inclusion : F ⟶ abelianQuotientStack (Scheme.fppfTopology.over T) scalars degreeOne presentation
  scalarModule : T.Modules
  degreeModule : T.Modules
  scalarForms : scalars.obj ⋙ forget AddCommGrpCat ≅
    Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁)
      scalarModule (𝟙_ (Scheme.Modules T))
  degreeForms : degreeOne.obj ⋙ forget AddCommGrpCat ≅
    Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁)
      degreeModule (𝟙_ (Scheme.Modules T))
  sheafify : ∀ U : Over T, HasWeakSheafify ((Scheme.fppfTopology.over T).over U) (Type u)
  locallyBijective : ∀ U : Over T,
    ((Scheme.fppfTopology.over T).over U).WEqualsLocallyBijective (Type u)
  action : letI : ∀ U, LocallySmall.{u} (F.obj U) := locallySmall
    Cones.PointedContractingA1Action (schemeStack T)
      (StackOver.ofSlice (Pseudofunctor.shrinkHoms F) groupoid stack).X
      (StackOver.ofSlice (Pseudofunctor.shrinkHoms F) groupoid stack).toBase
      (HodgeAtoms.schemeStackMap (𝟙 T))
  induced :
    @IsInducedQuotientScalarAction T F locallySmall scalars degreeOne presentation inclusion
      scalarModule degreeModule scalarForms degreeForms sheafify locallyBijective groupoid stack action

















end HodgeAtoms.Stack
