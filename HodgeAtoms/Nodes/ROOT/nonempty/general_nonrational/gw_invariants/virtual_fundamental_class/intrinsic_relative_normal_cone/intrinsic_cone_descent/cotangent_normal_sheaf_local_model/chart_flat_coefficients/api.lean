module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients

public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

universe w

section

variable {C : Type w} [SmallCategory C] (J : GrothendieckTopology C)
  [HasWeakSheafify J (Type w)]
  {U : C} [HasWeakSheafify (J.over U) (Type w)]

/-- The defining equation for `chartSliceYonedaProjection`: it is the sheafification
adjoint transpose of the presheaf morphism corresponding under Yoneda to the unit
section of the identity of `B.left`. -/
theorem chartSliceYonedaProjection_eq (B : Over U) :
    chartSliceYonedaProjection J B =
      ((sheafificationAdjunction (J.over U) (Type w)).homEquiv (yoneda.obj B)
        ((J.overPullback (Type w) U).obj
          ((presheafToSheaf J (Type w)).obj (yoneda.obj B.left)))).symm
        (yonedaEquiv.symm
          ((toSheafify J (yoneda.obj B.left)).app (op B.left) (𝟙 B.left))) := by
  rfl

end

end HodgeAtoms.Stack
