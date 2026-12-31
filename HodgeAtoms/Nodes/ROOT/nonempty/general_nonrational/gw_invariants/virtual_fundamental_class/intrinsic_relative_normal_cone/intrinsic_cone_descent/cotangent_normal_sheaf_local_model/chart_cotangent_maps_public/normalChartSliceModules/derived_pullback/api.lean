module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules

/-!
# The derived pullback to a chart through the slice, on complexes
-/

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The derived comparison is the one given on complexes by the ordinary comparison. -/
theorem normalChartDerivedPullbackComparison_iff {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let T := structureSheafCommRing (ofAlgSpace Z.V).toSchPseudofunctor
    let res := SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R) Z
    let chart := normalChartSliceModules hX Z
    let η := inducedEtaleRingedToposMorphism Z.v hX (algebraicSpace_isDeligneMumford Z.V)
    ∀ [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R))]
      [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (R.over Z)))]
      [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf T))],
    letI : (Sheaf.modulePullback R T η).Additive :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R T η).choose
    ∀
      [PreservesFiniteLimits res] [PreservesFiniteColimits res] [res.Additive]
      [PreservesFiniteLimits chart] [PreservesFiniteColimits chart] [chart.Additive]
      (e : dmStackDerivedPullback Z.v hX (algebraicSpace_isDeligneMumford Z.V) ≅
        (res.mapDerivedCategory (C₂ := SheafOfModules.{u + 1} (ringCatSheaf (R.over Z)))) ⋙
          chart.mapDerivedCategory),
      normalChartDerivedPullbackComparison hX Z e ↔
        ∃ ordinary : Sheaf.modulePullback R T η ≅ res ⋙ chart,
          normalChartModulePullbackComparison hX Z ordinary ∧
          ∀ K : CochainComplex (SheafOfModules.{u + 1} (ringCatSheaf R)) ℤ,
            e.hom.app (DerivedCategory.Q.obj K) ≫
              chart.mapDerivedCategory.map ((res.mapDerivedCategoryFactors
                (C₂ := SheafOfModules.{u + 1} (ringCatSheaf (R.over Z)))).hom.app K) ≫
              chart.mapDerivedCategoryFactors.hom.app ((res.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) =
            (Sheaf.ringedToposPullbackCochainComparison R T η).app K ≫
              DerivedCategory.Q.map ((NatIso.mapHomologicalComplex ordinary (ComplexShape.up ℤ)).hom.app K) := by
  intro R T res chart η locA locB locE h₁ h₂ h₃ h₄ h₅ h₆ e
  exact Iff.rfl

end HodgeAtoms.Stack
