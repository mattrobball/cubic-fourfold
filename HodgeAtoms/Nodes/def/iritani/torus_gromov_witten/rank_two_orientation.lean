module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.transport_orientation
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.stage_orientation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.inclusion_gysin_equivariance
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.self_map.integral_coefficients.api
import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2.api.coefficient_fundamental_class_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Transport complex orientation from a smooth projective base to the finite
model, retaining the rational fundamental class after change of coefficients. -/
theorem exists_rankTwoOrientation (n : ℕ) (B : Over (Spec (CommRingCat.of ℂ)))
    [SmoothOfRelativeDimension n B.hom] [AlgebraicGeometry.IsProjective B.hom]
    [ConnectedSpace B.left] (N : TopCat.{0}) (e : ComplexPoint B ≃ₜ N) :
    ∃ (h : T2Space N) (c : CompactSpace N) (a : ChartedSpace (Fin (2*n) → ℝ) N)
      (o : @HomologicalOrientation N (Fin (2*n) → ℝ) _ h _ _ _ a (2*n)),
      homologyMap ℂ (2*n) (TopCat.ofHom e.toContinuousMap)
        (qToCHomology _ _ (rationalFundamentalClass n B)) =
        @coefficientFundamentalClass ℂ _ (2*n) N _ h a c o := by
  let : ChartedSpace (Fin (2*n) → ℝ) (ComplexPoint B) :=
    complexChartRealCharts n (ComplexPoint B)
  obtain ⟨h,c,a,o,ho⟩ := exists_borelOrientation_of_homeomorph (2*n) (ComplexPoint B) N
    (complexChartTauOrientationData n (ComplexPoint B)) e
  refine ⟨h,c,a,o,?_⟩
  rw [← ho ℂ, rationalFundamentalClass_eq_coeff_sealed n B,
    coefficientFundamentalClass_value, coefficientFundamentalClass_value]
  exact congrArg (homologyMap ℂ (2*n) (TopCat.ofHom e.toContinuousMap))
    (qToCHomology_generalChainCoefficientChange (TopCat.of (ComplexPoint B)) (2*n) _)

end HodgeAtoms
