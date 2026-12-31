module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.chosen_witness_transport_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serre_one_chern_pairing.rational_hodge_tau_ceti_kronecker_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing.api

public section

open AlgebraicGeometry CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- The rational integration over `Y`, pulled back along the degreewise Betti comparison
`e` from Tau Ceti to HodgeConjecture singular cohomology, is the mixed Kronecker pairing
of the degree-`2N` component against the rational fundamental class. -/
@[blueprint "rational_integration_eq_mixed_kronecker"]
theorem rationalIntegration_eq_mixedKroneckerPairing
    (Y : SmoothProjectiveComplexVariety) (N : ℕ) [SmoothOfRelativeDimension N Y.structureMap] :
    let TY : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
    let H : ℕ → Type := fun r => ↥(TY.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)
    let eQ : ∀ j, H j ≃ₗ[ℚ] AlgebraicTopology.Singular.Cohomology ℚ TY j := fun j =>
      ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) j).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℚ) TY))).toLinearEquiv
    let integral : (⨁ r : ℕ, H r) →ₗ[ℚ] ℚ :=
      (rationalIntegration N Y.over).comp (DirectSum.congrLinearEquiv eQ).toLinearMap
    ∀ v : ⨁ r : ℕ, H r,
      integral v = mixedKroneckerPairing ℚ TY (2 * N)
        (DirectSum.component ℚ ℕ H (2 * N) v) (rationalFundamentalClass N Y.over) := by
  dsimp only
  intro v
  rw [LinearMap.comp_apply]
  have htrace (w : ⨁ k : ℕ,
      AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) k) :
      rationalIntegration N Y.over w =
        AlgebraicTopology.Singular.cohomologyEquivDualHomology ℚ
          (TopCat.of (ComplexPoint Y.over)) (2 * N) (w (2 * N))
          (rationalFundamentalClass N Y.over) := rfl
  rw [htrace]
  have hgen : ∀ γ : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * N)),
      AlgebraicTopology.Singular.cohomologyEquivDualHomology ℚ
        (TopCat.of (ComplexPoint Y.over)) (2 * N)
        (((Iso.refl _).trans
          ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) (2 * N)).mapIso
            (Classical.choose (betti_hc_cochain_comparison ℚ)
              (TopCat.of (ComplexPoint Y.over))))).toLinearEquiv γ)
        (rationalFundamentalClass N Y.over) =
      mixedKroneckerPairing ℚ (TopCat.of (ComplexPoint Y.over)) (2 * N) γ
        (rationalFundamentalClass N Y.over) := by
    intro γ
    rw [chosenWitnessTransportEq (TopCat.of (ComplexPoint Y.over)) (2 * N) γ]
    rw [rationalHodgeTauCetiKroneckerComparison (TopCat.of (ComplexPoint Y.over)) (2 * N)]
    have hiso : (cochainModelComparison ℚ (TopCat.of (ComplexPoint Y.over)) (2 * N)).hom
        ((cochainModelComparison ℚ (TopCat.of (ComplexPoint Y.over)) (2 * N)).symm.toLinearEquiv γ)
        = γ := by
      exact ConcreteCategory.congr_hom
        (cochainModelComparison ℚ (TopCat.of (ComplexPoint Y.over)) (2 * N)).inv_hom_id γ
    rw [hiso]
    rw [mixedKroneckerPairing_rat_apply]
  exact hgen (v (2 * N))

end HodgeAtoms
