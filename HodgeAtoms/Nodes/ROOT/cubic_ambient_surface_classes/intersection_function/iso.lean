module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.intersection_function
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_iso_singular_cohomology_equiv

import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.intersection_function.api
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_iso_singular_cohomology_equiv.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api.rational_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration.api.rationalIntegration_degreeComponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class.api
public import Mathlib.AlgebraicGeometry.QuasiAffine

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- Pullback under a complex scheme isomorphism preserves rational fourfold intersections. -/
@[blueprint "fourfold_intersection_iso"]
theorem fourfoldIntersection_iso
    (X Y : Over (Spec (CommRingCat.of ℂ))) (e : X ≅ Y)
    [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.IsIntegral Y.left]
    [IsProjective X.hom] [IsProjective Y.hom]
    [Smooth X.hom] [Smooth Y.hom]
    [SmoothOfRelativeDimension 4 X.hom] [SmoothOfRelativeDimension 4 Y.hom]
    (a b : (TopCat.of (ComplexPoint Y)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 4) :
    fourfoldIntersection X (fourfoldIsoSingularCohomologyEquiv X Y 4 e a)
      (fourfoldIsoSingularCohomologyEquiv X Y 4 e b) = fourfoldIntersection Y a b := by
  let T := TopCat.of (ComplexPoint X)
  let S := TopCat.of (ComplexPoint Y)
  let f : T ⟶ S := complexAnalytification.map e.hom
  rw [fourfoldIntersection_apply, fourfoldIntersection_apply,
    fourfoldIsoSingularCohomologyEquiv_apply, fourfoldIsoSingularCohomologyEquiv_apply]
  change rationalIntegration 4 X (DirectSum.of (β := fun k => Cohomology ℚ T k) 8
      ((cochainModelComparison ℚ T 8).inv
        (T.singularCup ℚ (λ_ _).inv (λ_ _).hom 4 4 8 rfl
          (TopCat.singularCohomologyMap f 4 a) (TopCat.singularCohomologyMap f 4 b)))) =
    rationalIntegration 4 Y (DirectSum.of (β := fun k => Cohomology ℚ S k) 8
      ((cochainModelComparison ℚ S 8).inv (S.singularCup ℚ (λ_ _).inv (λ_ _).hom 4 4 8 rfl a b)))
  rw [TopCat.singularCup_naturality]
  let q := S.singularCup ℚ (λ_ _).inv (λ_ _).hom 4 4 8 rfl a b
  have hCancel (U : TopCat.{0})
      (x : U.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 8) :
      (cochainModelComparison ℚ U 8).hom ((cochainModelComparison ℚ U 8).inv x) = x :=
    ConcreteCategory.congr_hom (cochainModelComparison ℚ U 8).inv_hom_id x
  have hPull :
      (cochainModelComparison ℚ T 8).inv (TopCat.singularCohomologyMap f 8 q) =
        cohomologyMap ℚ 8 f ((cochainModelComparison ℚ S 8).inv q) := by
    apply (cochainModelComparison ℚ T 8).toLinearEquiv.injective
    change (cochainModelComparison ℚ T 8).hom
        ((cochainModelComparison ℚ T 8).inv (TopCat.singularCohomologyMap f 8 q)) =
      (cochainModelComparison ℚ T 8).hom (cohomologyMap ℚ 8 f ((cochainModelComparison ℚ S 8).inv q))
    rw [hCancel, rationalCochainModelComparison_naturality, hCancel]
  change rationalIntegration 4 X (DirectSum.of (β := fun k => Cohomology ℚ T k) 8
      ((cochainModelComparison ℚ T 8).inv (TopCat.singularCohomologyMap f 8 q))) =
    rationalIntegration 4 Y (DirectSum.of (β := fun k => Cohomology ℚ S k) 8
      ((cochainModelComparison ℚ S 8).inv q))
  have hFund : homologyMap ℚ 8 f (rationalFundamentalClass 4 X) = rationalFundamentalClass 4 Y :=
    rationalFundamentalClass_map_iso 4 X Y e
  rw [hPull, rationalIntegration_degreeComponent, rationalIntegration_degreeComponent,
    cohomologyEquivDualHomology_cohomologyMap, hFund]

end HodgeAtoms
