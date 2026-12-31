module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange_zero_unit
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange_zero_unit

public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

namespace HodgeAtoms.Stack

universe u v w

/-- Unfolding equation for `transportedQuotientUnitSection`. -/
theorem transportedQuotientUnitSection_def
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {A B : Sheaf J AddCommGrpCat.{w}} (fd : A ⟶ B) (U : C)
    (monD : MonoidalCategory (sliceQuotientObjects J A B fd U))
    (hMD : monD = quotientPicardMonoidal J (Arrow.mk fd) ⟨op U⟩)
    (W : Over U) :
    transportedQuotientUnitSection fd U monD hMD W =
      Eq.mp (congrArg (fun m' =>
          (@MonoidalCategoryStruct.tensorUnit _ _ m'.toMonoidalCategoryStruct).torsor.sheaf.obj.obj
            (op W))
        hMD.symm)
        ((((abelianQuotientStack_picardStructure J A B fd).choose_spec.choose_spec.choose_spec.1
          U).2.2.2.1.choose.iso.hom.hom.hom.app (op W))
          (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0))) := by
  rfl

end HodgeAtoms.Stack
