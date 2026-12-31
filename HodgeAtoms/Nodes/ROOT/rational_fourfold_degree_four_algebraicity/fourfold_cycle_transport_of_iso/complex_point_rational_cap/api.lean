module
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.complex_point_rational_cap
import all HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.complex_point_rational_cap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory

namespace HodgeAtoms

/-- Unfolding equation for `complexPointRationalCap`. -/
@[blueprint "complex_point_rational_cap_eq"]
theorem complexPointRationalCap_eq
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left] [IsProjective X.hom]
    (m : ℕ) [SmoothOfRelativeDimension m X.hom] (k : ℕ) (hk : k ≤ m) :
    complexPointRationalCap X m k hk =
      let ori := complexChartTauOrientation m (ComplexPoint X)
      letI : ChartedSpace (Fin (2 * m) → ℝ) (ComplexPoint X) := ori.choose
      HodgeAtoms.Nodes.rationalCapWithFundamentalClass (2 * m) (ComplexPoint X)
        ori.choose_spec.choose (2 * m - 2 * k) (2 * k)
        (Nat.sub_add_cancel (Nat.mul_le_mul_left 2 hk)) := by
  rfl

end HodgeAtoms
