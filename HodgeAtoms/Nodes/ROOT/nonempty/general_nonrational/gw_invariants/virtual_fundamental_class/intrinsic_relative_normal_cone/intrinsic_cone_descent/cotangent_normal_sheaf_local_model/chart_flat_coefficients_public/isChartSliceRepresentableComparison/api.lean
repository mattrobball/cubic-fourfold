module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartSliceRepresentableComparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartSliceRepresentableComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

universe w

/-- The defining equation for `isChartSliceRepresentableComparison`: the comparison
holds exactly when the stated square of the relative isomorphism commutes. -/
theorem isChartSliceRepresentableComparison_iff
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (U : C) (V : D) (B : Over U) (W : Over V)
    [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
    [HasWeakSheafify (J.over U) (Type w)] [HasWeakSheafify (K.over V) (Type w)]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    (v : Sheaf.RingedToposMorphism R T)
    (rEt : Sheaf.RingedToposMorphism R (R.over U))
    (rFl : Sheaf.RingedToposMorphism T (T.over V))
    (vU : Sheaf.RingedToposMorphism (R.over U) (T.over V))
    (square : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp rEt vU) (Sheaf.RingedToposMorphism.comp v rFl))
    (restrictionEt : rEt.geometric.L ≅ J.overPullback (Type w) U)
    (restrictionFl : rFl.geometric.L ≅ K.overPullback (Type w) V)
    (absolute :
      v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj B.left)) ⟶
        (presheafToSheaf K (Type w)).obj (yoneda.obj W.left))
    (relative :
      vU.geometric.L.obj ((presheafToSheaf (J.over U) (Type w)).obj (yoneda.obj B)) ≅
        (presheafToSheaf (K.over V) (Type w)).obj (yoneda.obj W)) :
    isChartSliceRepresentableComparison U V B W R T v rEt rFl vU square
        restrictionEt restrictionFl absolute relative ↔
      CommSq relative.hom
        (vU.geometric.L.map (chartSliceYonedaProjection J B ≫
          restrictionEt.inv.app ((presheafToSheaf J (Type w)).obj (yoneda.obj B.left))))
        (chartSliceYonedaProjection K W)
        (square.toGeometricIso.alpha.hom.app
            ((presheafToSheaf J (Type w)).obj (yoneda.obj B.left)) ≫
          rFl.geometric.L.map absolute ≫
          restrictionFl.hom.app
            ((presheafToSheaf K (Type w)).obj (yoneda.obj W.left))) :=
  Iff.rfl

end HodgeAtoms.Stack
