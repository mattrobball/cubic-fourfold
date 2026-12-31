module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.complex_point_rational_cap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.AlgebraicGeometry.Birational.Birational
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.complex_point_rational_cap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.child1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dominant_graph_resolution.surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.birational_degree_functionFieldMapIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.birational_degree_one_of_functionFieldMapIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.inclusion_gysin_equivariance

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology.Singular CategoryTheory

namespace HodgeAtoms

/-- A proper birational morphism of smooth projective complex varieties sends the rational
fundamental class to the rational fundamental class. -/
theorem rationalFundamentalClass_map_of_birational
    (N : ℕ) (X Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.IsIntegral Y.left]
    [IsProjective X.hom] [IsProjective Y.hom]
    [SmoothOfRelativeDimension N X.hom] [SmoothOfRelativeDimension N Y.hom]
    (f : X ⟶ Y) [IsProper f.left]
    (hbirational : Scheme.BirationalOver f.left (𝟙 Y.left)) :
    homologyMap ℚ (2 * N) (complexAnalytification.map f) (rationalFundamentalClass N X) =
      rationalFundamentalClass N Y := by
  have hDom0 : IsDominant f.left := birational_proper_isDominant f.left hbirational
  obtain ⟨hDom, d, hDegree, _, hRat⟩ :=
    generic_degree_fundamental_class N X Y f (dominantProperSurjectivePoints X Y f)
  have hIso := birational_degree_functionFieldMapIso f.left hbirational
  have hDegreeOne := birational_degree_one_of_functionFieldMapIso ℂ f.left hIso
  have hd : d = 1 := Option.some.inj (hDegree.symm.trans hDegreeOne)
  rw [hd, Nat.cast_one, one_smul] at hRat
  rw [rationalFundamentalClass_eq_analytic_orientation,
    rationalFundamentalClass_eq_analytic_orientation]
  exact hRat

/-- For a proper birational morphism of smooth projective complex varieties, pushing forward
the cap product of a pulled back class with the fundamental class gives the cap product of
the class with the fundamental class of the target. -/
theorem complexPointRationalCap_push_pull_of_birational
    (X Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.IsIntegral Y.left]
    [IsProjective X.hom] [IsProjective Y.hom]
    (m : ℕ) [SmoothOfRelativeDimension m X.hom] [SmoothOfRelativeDimension m Y.hom]
    (f : X ⟶ Y) [IsProper f.left]
    (hbirational : Scheme.BirationalOver f.left (𝟙 Y.left)) (k : ℕ) (hk : k ≤ m)
    (α : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)
      (2 * m - 2 * k)).obj (Opposite.op (TopCat.of (ComplexPoint Y)))) :
    homologyMap ℚ (2 * k) (complexAnalytification.map f)
        (complexPointRationalCap X m k hk
          ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)
            (2 * m - 2 * k)).map (complexAnalytification.map f).op α)) =
      complexPointRationalCap Y m k hk α := by
  have hFund := rationalFundamentalClass_map_of_birational m X Y f hbirational
  rw [complexPointRationalCap_eq, complexPointRationalCap_eq]
  let oriX := complexChartTauOrientation m (ComplexPoint X)
  let oriY := complexChartTauOrientation m (ComplexPoint Y)
  let _ : ChartedSpace (Fin (2 * m) → ℝ) (ComplexPoint X) := oriX.choose
  let _ : ChartedSpace (Fin (2 * m) → ℝ) (ComplexPoint Y) := oriY.choose
  have hX := rationalFundamentalClass_eq_coeff m X
  have hY := rationalFundamentalClass_eq_coeff m Y
  exact Nodes.rationalCapWithFundamentalClass_naturality (2 * m) (ComplexPoint X)
    (ComplexPoint Y) oriX.choose_spec.choose oriY.choose_spec.choose
    (2 * m - 2 * k) (2 * k) (Nat.sub_add_cancel (Nat.mul_le_mul_left 2 hk))
    (complexAnalytification.map f)
    ((congrArg _ hX.symm).trans (hFund.trans hY)) α

end HodgeAtoms
