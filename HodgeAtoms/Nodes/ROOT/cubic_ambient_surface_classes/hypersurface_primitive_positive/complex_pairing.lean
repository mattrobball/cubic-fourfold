module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.intersection_function
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.intersection_function.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration.api.rationalIntegration_degreeComponent

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.rational_complex_comparison.betti_hc_ulift_evaluation_on_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.rational_complex_comparison.integral_homology_cycle_coordinates
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.orthogonal_kills_hyperplane.kronecker_dual_bridge
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.complex_coefficient_cup
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.rational_complex_comparison.kronecker_evaluation_coefficient_compatibility

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- The rational fourfold pairing extends to the complex cup pairing on the same
complex-oriented fundamental class. -/
@[blueprint "fourfold_intersection_complex_pairing"]
theorem fourfoldIntersection_complexPairing (Y : Over (Spec (CommRingCat.of ℂ)))
    [Smooth Y.hom] [SmoothOfRelativeDimension 4 Y.hom] [IsProjective Y.hom]
    [ConnectedSpace Y.left] :
    let T := TopCat.of (ComplexPoint Y)
    let Q := ModuleCat.of ℚ ℚ
    let C := ModuleCat.of ℂ ℂ
    let c := Classical.choose (integral_complex_fundamental_class 4 Y).exists
    ∀ (a b : T.singularCohomology Q ℚ Q 4),
      (T.singularKronecker ℂ 8
        (T.singularCup ℂ (λ_ C).inv (λ_ C).hom 4 4 8 rfl
          (rationalToComplexCohomology T 4 a) (rationalToComplexCohomology T 4 b))).hom
        (integralToComplexHomology (ComplexPoint Y) 8 c) =
          (fourfoldIntersection Y a b : ℂ) := by
  intro T Q C c a b
  rw [fourfoldIntersection_apply, rationalIntegration_degreeComponent]
  let cup := T.singularCup ℚ (λ_ Q).inv (λ_ Q).hom 4 4 8 rfl a b
  have hcup : rationalToComplexCohomology T 8 cup =
      T.singularCup ℂ (λ_ C).inv (λ_ C).hom 4 4 8 rfl
        (rationalToComplexCohomology T 4 a) (rationalToComplexCohomology T 4 b) := by
    simp only [rationalToComplexCohomology_apply]
    exact (complexCoefficientCupMultiplicative T).2.2.1 4 4 a b
  rw [← hcup, kroneckerDualBridge]
  have hcochain (K : Type) [Field K] :
      Classical.choose (betti_hc_cochain_comparison K) T = bettiHcCochainIso K T := by
    apply Iso.ext
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    exact ((Classical.choose_spec (betti_hc_cochain_comparison K)).1 T n w).trans
      (bettiHcCochainIso_hom_f_apply K T n w).symm
  let liftQ := actualComplexPointSingularCohomologyULiftIso Y ℚ 8
  let liftC := actualComplexPointSingularCohomologyULiftIso Y ℂ 8
  let γ := liftQ.inv cup
  let δ := ((rationalToComplexBettiCoefficients T).1.2.1 8).hom γ
  have hγ : liftQ.hom γ = cup := ConcreteCategory.congr_hom liftQ.inv_hom_id cup
  have hδ : liftC.hom δ = rationalToComplexCohomology T 8 cup := by
    rw [rationalToComplexCohomology_apply]
    change _ = (liftC.hom.hom (((singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 8).hom γ))
    dsimp only [δ]
    rw [(rationalToComplexBettiCoefficients T).2.2.1 8]
    rfl
  obtain ⟨z, hz, hzCoeff⟩ := integral_homology_cycle_coordinates T 8 c
  obtain ⟨zQ, hzQ, hzQChain⟩ := hzCoeff ℚ
  obtain ⟨zC, hzC, hzCChain⟩ := hzCoeff ℂ
  let DQ := T.singularCochainComplex (ModuleCat.of ℚ (ULift ℚ)) ℚ (ModuleCat.of ℚ (ULift ℚ))
  let DC := T.singularCochainComplex (ModuleCat.of ℂ (ULift ℂ)) ℂ (ModuleCat.of ℂ (ULift ℂ))
  obtain ⟨x, hx⟩ := DQ.moduleCat_homologyπ_surjective 8 γ
  obtain ⟨y, hy⟩ := DC.moduleCat_homologyπ_surjective 8 δ
  have hQ := betti_hc_ulift_evaluation_on_cycle Y ℚ 8 x zQ z hzQChain
  have hC := betti_hc_ulift_evaluation_on_cycle Y ℂ 8 y zC z hzCChain
  change (DQ.homologyπ 8) x = γ at hx
  change (DC.homologyπ 8) y = δ at hy
  change (SingularChainComplex ℚ T).homologyπ 8 zQ = rationalFundamentalClass 4 Y at hzQ
  change (SingularChainComplex ℂ T).homologyπ 8 zC =
    integralToComplexHomology (ComplexPoint Y) 8 c at hzC
  change cohomologyEquivDualHomology ℚ T 8
    (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 8).mapIso
      (Classical.choose (betti_hc_cochain_comparison ℚ) T)).hom (liftQ.hom (DQ.homologyπ 8 x)))
    ((SingularChainComplex ℚ T).homologyπ 8 zQ) = _ at hQ
  change cohomologyEquivDualHomology ℂ T 8
    (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 8).mapIso
      (Classical.choose (betti_hc_cochain_comparison ℂ) T)).hom (liftC.hom (DC.homologyπ 8 y)))
    ((SingularChainComplex ℂ T).homologyπ 8 zC) = _ at hC
  rw [hx, hγ, hzQ, hcochain ℚ] at hQ
  rw [hy, hδ, hzC] at hC
  have htransC : ∀ γ : T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 8,
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 8).mapIso
        (Classical.choose (betti_hc_cochain_comparison ℂ) T)).hom γ =
      (cochainModelComparison ℂ T 8).inv γ := by
    intro γ
    show HomologicalComplex.homologyMap (Classical.choose (betti_hc_cochain_comparison ℂ) T).hom
          8 γ =
        HomologicalComplex.homologyMap (bettiHcCochainIso ℂ T).hom 8 γ
    rw [hcochain ℂ]
  rw [← htransC]
  change cohomologyEquivDualHomology ℂ T 8
    (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 8).mapIso
      (Classical.choose (betti_hc_cochain_comparison ℂ) T)).hom
        (rationalToComplexCohomology T 8 cup)) (integralToComplexHomology (ComplexPoint Y) 8 c) =
    (cohomologyEquivDualHomology ℚ T 8 ((cochainModelComparison ℚ T 8).inv cup)
      (rationalFundamentalClass 4 Y) : ℂ)
  rw [hC, cochainModelComparison_eq_homologyMapIso]
  have hcomparison :
      (HomologicalComplex.homologyMapIso (bettiHcCochainIso ℚ T).symm 8).inv =
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 8).mapIso
          (bettiHcCochainIso ℚ T)).hom := by rfl
  rw [hcomparison, hQ]
  exact kronecker_evaluation_coefficient_compatibility Y 4 z hz γ δ x y hx hy rfl

end HodgeAtoms
