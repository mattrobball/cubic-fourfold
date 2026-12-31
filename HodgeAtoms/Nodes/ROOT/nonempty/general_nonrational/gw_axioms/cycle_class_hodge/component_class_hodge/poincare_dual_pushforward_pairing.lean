module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiCompare
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import Mathlib.Topology.GDelta.MetrizableSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.component_class_hodge.poincare_dual_pushforward_pairing.cup_cap
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.poincare_duality_eq_cap
import HodgeAtoms.Nodes.Concepts.EquivariantComplexGysinPushforward.self_intersection.complex_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_cup_degree.intersection_cup_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.coeff_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- The Poincaré cup-product pairing on `X(ℂ)`, defined as the integral over `X(ℂ)` of the cup
product, of the complexified Poincaré dual of `f_* [Y]_ℚ` with a class `y ∈ H^{2k}(X(ℂ); ℂ)`
equals the integral of `f^* y` over `Y(ℂ)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.component_class_hodge.poincare_dual_pushforward_pairing"]
theorem poincare_dual_pushforward_pairing
    (X Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [IsProjective X.hom]
    [AlgebraicGeometry.IsIntegral Y.left] [IsProjective Y.hom]
    (d k : ℕ) [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension k Y.hom]
    (hk : k ≤ d) (f : Y ⟶ X)
    (y : (TopCat.of (ComplexPoint X)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * k)) :
    letI : Smooth X.hom := SmoothOfRelativeDimension.smooth d X.hom
    let TX : TopCat.{0} := TopCat.of (ComplexPoint X)
    let TY : TopCat.{0} := TopCat.of (ComplexPoint Y)
    let cZ : AlgebraicTopology.Singular.Homology ℤ TY (2 * k) :=
      Classical.choose (ExistsUnique.exists
        (analytic_manifold_orientation_fundamental_class k Y).2.2.2)
    let cQ : AlgebraicTopology.Singular.Homology ℚ TY (2 * k) :=
      (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 TY (2 * k) cZ
    let αQ : TX.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * d - 2 * k) :=
      smoothProjectivePoincareDuality X d k hk
        (AlgebraicTopology.Singular.homologyMap ℚ (2 * k)
          (TopCat.ofHom (Point.continuousMap f)) cQ)
    let αC : TX.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * d - 2 * k) :=
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) (2 * d - 2 * k)).mapIso
        (singularCochainULiftIso ℂ TX).1).hom.hom
          ((@complexCoefficients.{0} (ComplexPoint X) inferInstance (2 * d - 2 * k)).1.1
            ((actualComplexPointSingularCohomologyULiftIso X ℚ (2 * d - 2 * k)).symm.hom.hom αQ))
    let HX : ℕ → Type := fun n =>
      TX.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n
    let BX : LinearMap.BilinMap ℂ (DirectSum ℕ HX) ℂ :=
      tauCetiPoincarePairing d X
    BX (DirectSum.lof ℂ ℕ HX (2 * d - 2 * k) αC) (DirectSum.lof ℂ ℕ HX (2 * k) y) =
      integration k Y
        (DirectSum.lof ℂ ℕ (fun n => AlgebraicTopology.Singular.Cohomology ℂ TY n) (2 * k)
          (HodgeAtoms.complexBettiCompare TY (2 * k)
            (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
              (ModuleCat.of ℂ ℂ) (2 * k)).map
                (Opposite.op (TopCat.ofHom (Point.continuousMap f)))).hom y))) := by
  classical
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth d X.hom
  intro TX TY cZ cQ αQ αC HX BX
  have hcQ : cQ = rationalFundamentalClass k Y :=
    (rationalFundamentalClass_eq_analytic_orientation k Y).symm
  have hdeg : 2 * d - 2 * k + 2 * k = 2 * d := by omega
  let w := AlgebraicTopology.Singular.homologyMap ℚ (2 * k)
    (TopCat.ofHom (Point.continuousMap f)) cQ
  have hcap : complexPointRationalCap X d k hk αQ = w := by
    have h := congrArg (fun g => g αQ) (smoothProjectivePoincareDuality_eq_cap X d k hk)
    exact h.symm.trans ((smoothProjectivePoincareDuality X d k hk).symm_apply_apply w)
  have hαC : αC = rationalToComplexCohomology TX (2 * d - 2 * k) αQ := by
    have h := complexCoefficients_actualIso_eq_rationalToComplex X (2 * d - 2 * k) αQ
    rw [actualComplexPointSingularCohomologyULiftIso_eq_mapIso X ℂ] at h
    exact h
  have hRHS : integration k Y
        (DirectSum.lof ℂ ℕ (fun n => AlgebraicTopology.Singular.Cohomology ℂ TY n) (2 * k)
          (HodgeAtoms.complexBettiCompare TY (2 * k)
            (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
              (ModuleCat.of ℂ ℂ) (2 * k)).map
                (Opposite.op (TopCat.ofHom (Point.continuousMap f)))).hom y))) =
      mixedKroneckerPairing ℂ TX (2 * k) y w := by
    refine (integration_lof_complexBettiCompare k Y _).trans ?_
    rw [← hcQ]
    exact mixedKroneckerPairing_naturality ℂ (TopCat.ofHom (Point.continuousMap f)) (2 * k) y cQ
  refine Eq.trans ?_ hRHS.symm
  have hy : y ∈ Submodule.span ℂ (Set.range (rationalToComplexCohomology TX (2 * k))) := by
    let ori := complexChartTauOrientation d (ComplexPoint X)
    let _ : ChartedSpace (Fin (2 * d) → ℝ) (ComplexPoint X) := ori.choose
    rw [compactManifold_rationalToComplex_span_eq_top (2 * d) (ComplexPoint X) (2 * k)]
    exact Submodule.mem_top
  have hgen : ∀ v : TX.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * k),
      BX (DirectSum.lof ℂ ℕ HX (2 * d - 2 * k) αC)
          (DirectSum.lof ℂ ℕ HX (2 * k) (rationalToComplexCohomology TX (2 * k) v)) =
        mixedKroneckerPairing ℂ TX (2 * k) (rationalToComplexCohomology TX (2 * k) v) w := by
    intro v
    refine (tauCetiPoincarePairing_lof_lof d X (2 * d - 2 * k) (2 * k) hdeg αC _).trans ?_
    rw [hαC, mixedKronecker_rationalToComplex_cup_eq_cap,
      ← complexPointRationalCap_eq_standardCap X d k hk hdeg αQ, hcap]
    exact (ChernPairing.changeQC_mixedKronecker TX (2 * k) v w).symm
  refine Submodule.span_induction
    (p := fun y _ => BX (DirectSum.lof ℂ ℕ HX (2 * d - 2 * k) αC)
      (DirectSum.lof ℂ ℕ HX (2 * k) y) = mixedKroneckerPairing ℂ TX (2 * k) y w)
    ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨v, rfl⟩
    exact hgen v
  · rw [map_zero, map_zero, map_zero, LinearMap.zero_apply]
  · intro a b _ _ ha hb
    rw [map_add, map_add, map_add, LinearMap.add_apply, ha, hb]
  · intro c a _ ha
    rw [map_smul, map_smul, map_smul, LinearMap.smul_apply, ha]

end HodgeAtoms
