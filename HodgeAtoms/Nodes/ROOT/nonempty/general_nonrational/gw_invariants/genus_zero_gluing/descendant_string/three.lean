module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.formula.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.perm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.evaluation_morphisms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_evaluation_cycle.api
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.degree_zero_primary_vanishing.degree_zero_fiber_constant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.orthogonal_kills_hyperplane.kronecker_dual_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison_unique
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_structure.pairing_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing.api
import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.rational_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.cohomology_cup_algebra
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.LinearAlgebra.SpecialLinearGroup

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped DirectSum

namespace HodgeAtoms

/-- The degree-zero three-point descendant correlator with a unit first insertion is the
integral of the cup product of the remaining two insertions. -/
theorem descendantStringThree
    (Y : SmoothProjectiveComplexVariety) :
    ∀ (a b' : ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)),
      let TY : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
      let H : ℕ → Type := fun r =>
        ↥(TY.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)
      let N := TopologicalSpace.dim Y.over.left
      letI : SmoothOfRelativeDimension N Y.over.hom :=
        inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
      let eQ : ∀ j, H j ≃ₗ[ℚ] AlgebraicTopology.Singular.Cohomology ℚ TY j := fun j =>
        ((Iso.refl _).trans
          ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) j).mapIso
            (Classical.choose (betti_hc_cochain_comparison ℚ) TY))).toLinearEquiv
      let integral : (⨁ r : ℕ, H r) →ₗ[ℚ] ℚ :=
        (rationalIntegration N Y.over).comp (DirectSum.congrLinearEquiv eQ).toLinearMap
      (descendantCorrelators Y 3 (fun _ => 0)).1 0
        (Fin.cons 1 (Fin.cons a (Fin.cons b' Fin.elim0))) =
        integral (a * b') := by
  intro a b' TY H N eQ integral
  have : SmoothOfRelativeDimension N Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  let α : Fin 3 → ⨁ r : ℕ, H r :=
    Fin.cons 1 (Fin.cons a (Fin.cons b' Fin.elim0))
  have hIntCmp : ∀ x : ⨁ r : ℕ, H r,
      ((integral x : ℚ) : ℂ) =
        integration N Y.over
          (DirectSum.lmap
            (fun r => (cochainModelComparison ℂ TY r).symm.toLinearEquiv.toLinearMap)
            (DirectSum.map (rationalToComplexCohomology TY) x)) := by
    intro x
    have hchoose :
        Classical.choose (betti_hc_cochain_comparison ℚ) TY = bettiHcCochainIso ℚ TY :=
      betti_hc_cochain_comparison_unique ℚ TY _
        (fun j φ => (Classical.choose_spec (betti_hc_cochain_comparison ℚ)).1 TY j φ)
    have heQ : eQ = fun j => (cochainModelComparison ℚ TY j).symm.toLinearEquiv := by
      funext j
      apply LinearEquiv.ext
      intro γ
      rw [cochainModelComparison_eq_homologyMapIso]
      show HomologicalComplex.homologyMap
          (Classical.choose (betti_hc_cochain_comparison ℚ) TY).hom j γ =
        HomologicalComplex.homologyMap (bettiHcCochainIso ℚ TY).hom j γ
      rw [hchoose]
    have hcomp : (DirectSum.component ℚ ℕ
          (fun k => AlgebraicTopology.Singular.Cohomology ℚ TY k) (2 * N))
          ((DirectSum.congrLinearEquiv eQ) x) =
        (cochainModelComparison ℚ TY (2 * N)).symm.toLinearEquiv (x (2 * N)) := by
      rw [← DirectSum.apply_eq_component]
      change (DirectSum.lmap (fun j => (eQ j).toLinearMap) x) (2 * N) =
        (cochainModelComparison ℚ TY (2 * N)).symm.toLinearEquiv (x (2 * N))
      rw [DirectSum.lmap_apply]
      exact congrArg (fun f => f (x (2 * N))) (congrFun heQ (2 * N))
    have hQint : integral x = AlgebraicTopology.Singular.cohomologyEquivDualHomology ℚ TY (2 * N)
        ((cochainModelComparison ℚ TY (2 * N)).symm.toLinearEquiv (x (2 * N)))
        (rationalFundamentalClass N Y.over) := by
      change rationalIntegration N Y.over ((DirectSum.congrLinearEquiv eQ) x) =
        AlgebraicTopology.Singular.cohomologyEquivDualHomology ℚ TY (2 * N)
          ((cochainModelComparison ℚ TY (2 * N)).symm.toLinearEquiv (x (2 * N)))
          (rationalFundamentalClass N Y.over)
      simp only [rationalIntegration, LinearMap.comp_apply, Module.Dual.eval_apply]
      rw [hcomp]
      rfl
    have hQbridge : ((AlgebraicTopology.Singular.cohomologyEquivDualHomology ℚ TY (2 * N)
          ((cochainModelComparison ℚ TY (2 * N)).symm.toLinearEquiv (x (2 * N)))
          (rationalFundamentalClass N Y.over) : ℚ) : ℂ) =
        (mixedKroneckerPairing ℚ TY (2 * N) (x (2 * N))
          (rationalFundamentalClass N Y.over) : ℂ) := by
      have hb := kroneckerDualBridge ℚ TY (2 * N) (x (2 * N))
        (rationalFundamentalClass N Y.over)
      rw [mixedKroneckerPairing_rat_apply]
      exact congrArg (fun t : ℚ => (t : ℂ)) hb.symm
    rw [hQint, integration_eq_mixedKroneckerPairing N Y.over]
    have hv : (DirectSum.lmap
          (fun r => (cochainModelComparison ℂ TY r).symm.toLinearEquiv.toLinearMap)
          (DirectSum.map (rationalToComplexCohomology TY) x)) (2 * N) =
        (cochainModelComparison ℂ TY (2 * N)).symm.toLinearEquiv
          (rationalToComplexCohomology TY (2 * N) (x (2 * N))) := rfl
    rw [hv]
    rw [show (cochainModelComparison ℂ TY (2 * N)).symm.toLinearEquiv
          (rationalToComplexCohomology TY (2 * N) (x (2 * N))) =
        (cochainModelComparison ℂ TY (2 * N)).inv
          (rationalToComplexCohomology TY (2 * N) (x (2 * N))) from rfl]
    have hcancel : (cochainModelComparison ℂ TY (2 * N)).hom
          ((cochainModelComparison ℂ TY (2 * N)).inv
            (rationalToComplexCohomology TY (2 * N) (x (2 * N)))) =
        rationalToComplexCohomology TY (2 * N) (x (2 * N)) := by
      have h := (cochainModelComparison ℂ TY (2 * N)).inv_hom_id
      exact congrArg (fun f => (ModuleCat.Hom.hom f)
        (rationalToComplexCohomology TY (2 * N) (x (2 * N)))) h
    rw [hcancel]
    rw [liebermanRationalStructurePairingCompatibility TY (2 * N)
      (x (2 * N)) (rationalFundamentalClass N Y.over)]
    exact hQbridge
  have hLHS : ((descendantCorrelators Y 3 (fun _ => 0)).1 0 α : ℂ) =
      numericalPrimaryCorrelator Y 3 0
        (fun i => DirectSum.map (rationalToComplexCohomology TY) (α i)) := by
    have h2cast : ((descendantCorrelators Y 3 (fun _ => 0)).2 0 α : ℂ) =
        numericalPrimaryCorrelator Y 3 0
          (fun i => DirectSum.map (rationalToComplexCohomology TY) (α i)) := by
      rw [descendantCorrelators_snd_apply]
      simp only [numericalPrimaryCorrelator]
      rw [sum_apply]
      rw [Rat.cast_sum]
      apply Finset.sum_congr rfl
      intro β _
      exact descendantCorrelators_one_cast_eq_primaryCorrelator Y 3 β α
    rw [← descendantNumericalCorrelator_zero Y 3 (fun _ => 0) α]
    exact h2cast
  have hOne : DirectSum.map (rationalToComplexCohomology TY)
      (1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ) = 1 := by
    have h1ℚ : (1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ) =
        DirectSum.of _ 0 ((TY).singularCochainComplex
          (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) |>.homologyπ 0
          ((TY).constSingularCocycle ℚ (𝟙 (ModuleCat.of ℚ ℚ)))) :=
      (singularCohomologyCupAlgebra TY ℚ).2.1
    have h1ℂ : (1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) =
        DirectSum.of _ 0 ((TY).singularCochainComplex
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) |>.homologyπ 0
          ((TY).constSingularCocycle ℂ (𝟙 (ModuleCat.of ℂ ℂ)))) :=
      (singularCohomologyCupAlgebra TY ℂ).2.1
    rw [h1ℚ, h1ℂ, DirectSum.map_of]
    congr 1
    rw [← rationalToComplexLinear_apply, rationalToComplexLinear_one]
  have hprim3 : numericalPrimaryCorrelator Y 3 0
        (fun i => DirectSum.map (rationalToComplexCohomology TY) (α i)) =
      integration N Y.over
        (DirectSum.lmap
          (fun r => (cochainModelComparison ℂ TY r).symm.toLinearEquiv.toLinearMap)
          (DirectSum.map (rationalToComplexCohomology TY) (α 0) *
            DirectSum.map (rationalToComplexCohomology TY) (α 1) *
            DirectSum.map (rationalToComplexCohomology TY) (α 2))) := by
    have hfun : (fun i : Fin 3 => DirectSum.map (rationalToComplexCohomology TY) (α i)) =
        ![DirectSum.map (rationalToComplexCohomology TY) (α 0),
          DirectSum.map (rationalToComplexCohomology TY) (α 1),
          DirectSum.map (rationalToComplexCohomology TY) (α 2)] := by
      funext i
      fin_cases i <;> rfl
    rw [hfun]
    exact (degree_zero_primary_correlators Y N).1 _ _ _
  have hRHS : ((integral (a * b') : ℚ) : ℂ) =
      integration N Y.over
        (DirectSum.lmap
          (fun r => (cochainModelComparison ℂ TY r).symm.toLinearEquiv.toLinearMap)
          (DirectSum.map (rationalToComplexCohomology TY) (α 0) *
            DirectSum.map (rationalToComplexCohomology TY) (α 1) *
            DirectSum.map (rationalToComplexCohomology TY) (α 2))) := by
    have h := hIntCmp (a * b')
    rw [rationalToComplexMap_mul] at h
    have h0 : α 0 = (1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ) := rfl
    have h1 : α 1 = a := rfl
    have h2 : α 2 = b' := rfl
    rw [h0, h1, h2, hOne]
    simpa only [one_mul] using h
  apply Rat.cast_injective (α := ℂ)
  exact (hLHS.trans hprim3).trans hRHS.symm

end HodgeAtoms
