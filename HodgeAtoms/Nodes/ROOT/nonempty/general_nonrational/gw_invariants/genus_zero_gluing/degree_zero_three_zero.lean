module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.perm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_structure.pairing_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.orthogonal_kills_hyperplane.kronecker_dual_bridge
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing.api

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular
open scoped DirectSum

namespace HodgeAtoms

/-- The three-point degree-zero descendant correlator with all cotangent powers zero equals
the rational integral of the ordered triple cup product. -/
theorem degreeZero_descendantCorrelators_three_zero
    (Y : SmoothProjectiveComplexVariety) :
    let TY := TopCat.of (ComplexPoint Y.over)
    let piece : ℕ → Type := fun r => ↥(TY.singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)
    let H := ⨁ r : ℕ, piece r
    let comp :
        (DirectSum ℕ fun d => (AlgebraicTopology.Singular.Cohomology ℚ TY d : Type)) ≃ₗ[ℚ] H :=
      DirectSum.congrLinearEquiv fun d => (cochainModelComparison ℚ TY d).toLinearEquiv
    let N := TopologicalSpace.dim Y.over.left
    letI : SmoothOfRelativeDimension N Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    let rationalIntegrationH : H →ₗ[ℚ] ℚ :=
      (rationalIntegration N Y.over).comp comp.symm.toLinearMap
    ∀ α : Fin 3 → H,
      (descendantCorrelators Y 3 (fun _ => 0)).1 0 α =
        rationalIntegrationH (List.ofFn α).prod := by
  intro TY piece H comp N rationalIntegrationH α
  classical
  have hcompSymm : comp.symm =
      DirectSum.congrLinearEquiv
        (fun j => (cochainModelComparison ℚ TY j).symm.toLinearEquiv) := by
    rfl
  have hIntCmp : ∀ x : H,
      ((rationalIntegrationH x : ℚ) : ℂ) =
        integration N Y.over
          (DirectSum.lmap
            (fun r => (cochainModelComparison ℂ TY r).symm.toLinearEquiv.toLinearMap)
            (DirectSum.map (rationalToComplexCohomology TY) x)) := by
    intro x
    have hcomp : (DirectSum.component ℚ ℕ
          (fun k => AlgebraicTopology.Singular.Cohomology ℚ TY k) (2 * N))
          ((DirectSum.congrLinearEquiv
            (fun j => (cochainModelComparison ℚ TY j).symm.toLinearEquiv)) x) =
        (cochainModelComparison ℚ TY (2 * N)).symm.toLinearEquiv (x (2 * N)) := by
      rw [← DirectSum.apply_eq_component]
      change (DirectSum.lmap
          (fun j => (cochainModelComparison ℚ TY j).symm.toLinearEquiv.toLinearMap) x)
          (2 * N) =
        (cochainModelComparison ℚ TY (2 * N)).symm.toLinearEquiv (x (2 * N))
      rw [DirectSum.lmap_apply]
      rfl
    have hQint : rationalIntegrationH x =
        AlgebraicTopology.Singular.cohomologyEquivDualHomology ℚ TY (2 * N)
          ((cochainModelComparison ℚ TY (2 * N)).symm.toLinearEquiv (x (2 * N)))
          (rationalFundamentalClass N Y.over) := by
      change rationalIntegration N Y.over (comp.symm x) = _
      rw [hcompSymm]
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
  have hprodList : (List.ofFn α).prod = α 0 * α 1 * α 2 := by
    have hofn : List.ofFn α = [α 0, α 1, α 2] := rfl
    rw [hofn]
    simp [mul_assoc]
  have hRHS : ((rationalIntegrationH (List.ofFn α).prod : ℚ) : ℂ) =
      integration N Y.over
        (DirectSum.lmap
          (fun r => (cochainModelComparison ℂ TY r).symm.toLinearEquiv.toLinearMap)
          (DirectSum.map (rationalToComplexCohomology TY) (α 0) *
            DirectSum.map (rationalToComplexCohomology TY) (α 1) *
            DirectSum.map (rationalToComplexCohomology TY) (α 2))) := by
    rw [hprodList]
    have h := hIntCmp (α 0 * α 1 * α 2)
    rw [rationalToComplexMap_mul, rationalToComplexMap_mul] at h
    exact h
  apply Rat.cast_injective (α := ℂ)
  exact (hLHS.trans hprim3).trans hRHS.symm

end HodgeAtoms
