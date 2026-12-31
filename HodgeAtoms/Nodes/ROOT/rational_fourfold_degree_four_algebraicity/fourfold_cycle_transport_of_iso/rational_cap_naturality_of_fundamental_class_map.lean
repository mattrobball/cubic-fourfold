module
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.complex_point_rational_cap
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_iso_singular_cohomology_equiv

import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.complex_point_rational_cap.api
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_iso_singular_cohomology_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.child1.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2
public import Mathlib.Topology.Separation.GDelta
public import TauCeti.Geometry.Manifold.ContMDiff.Defs

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory

namespace HodgeAtoms

/-- If a map between smooth projective complex varieties carries the rational complex-oriented
fundamental class to the target class, cap product with those classes is natural for the induced
singular-cohomology pullback. -/
@[blueprint "rational_cap_naturality_of_fundamental_class_map"]
theorem rationalCap_naturality_of_fundamental_class_map
    (V W : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral V.left] [AlgebraicGeometry.IsIntegral W.left]
    [IsProjective V.hom] [IsProjective W.hom]
    (m : ℕ) [SmoothOfRelativeDimension m V.hom] [SmoothOfRelativeDimension m W.hom]
    (k : ℕ) (hk : k ≤ m) (e : V ≅ W)
    (hFund :
      let oriV := complexChartTauOrientation m (ComplexPoint V)
      let oriW := complexChartTauOrientation m (ComplexPoint W)
      letI : ChartedSpace (Fin (2 * m) → ℝ) (ComplexPoint V) := oriV.choose
      letI : ChartedSpace (Fin (2 * m) → ℝ) (ComplexPoint W) := oriW.choose
      AlgebraicTopology.Singular.homologyMap ℚ (2 * m) (complexAnalytification.map e.hom)
        (coefficientFundamentalClass ℚ (2 * m) (ComplexPoint V) oriV.choose_spec.choose) =
          coefficientFundamentalClass ℚ (2 * m) (ComplexPoint W) oriW.choose_spec.choose)
    (β : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)
      (2 * m - 2 * k)).obj (Opposite.op (TopCat.of (ComplexPoint W)))) :
    AlgebraicTopology.Singular.homologyMap ℚ (2 * k) (complexAnalytification.map e.hom)
        (complexPointRationalCap V m k hk
          (fourfoldIsoSingularCohomologyEquiv V W (2 * m - 2 * k) e β)) =
      complexPointRationalCap W m k hk β := by
  have hpull :
      fourfoldIsoSingularCohomologyEquiv V W (2 * m - 2 * k) e β =
        (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)
          (2 * m - 2 * k)).map (complexAnalytification.map e.hom).op β :=
    fourfoldIsoSingularCohomologyEquiv_apply V W (2 * m - 2 * k) e β
  rw [hpull, complexPointRationalCap_eq, complexPointRationalCap_eq]
  let oriV := complexChartTauOrientation m (ComplexPoint V)
  let oriW := complexChartTauOrientation m (ComplexPoint W)
  letI : ChartedSpace (Fin (2 * m) → ℝ) (ComplexPoint V) := oriV.choose
  letI : ChartedSpace (Fin (2 * m) → ℝ) (ComplexPoint W) := oriW.choose
  exact Nodes.rationalCapWithFundamentalClass_naturality (2 * m) (ComplexPoint V)
    (ComplexPoint W) oriV.choose_spec.choose oriW.choose_spec.choose
    (2 * m - 2 * k) (2 * k) (Nat.sub_add_cancel (Nat.mul_le_mul_left 2 hk))
    (complexAnalytification.map e.hom) hFund β

end HodgeAtoms
