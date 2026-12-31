module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.degree_zero_three_marked_cotangent_trivial

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular
open scoped DirectSum

namespace HodgeAtoms

/-- The rational third clause of `fundamental_solution_normalization`, for the
concrete fixed-class descendant bracket at homology class zero: with `n ≥ 1`,
`b` at the last marking only, insertions `α, w, β` in order, the bracket is
the rational cup pairing of `α * (ordered product of w)` with `β` when
`b = n - 1`, and zero otherwise. This is independent of any choice of
multilinear representative of the fixed-zero bracket. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.fundamental_solution_normalization.fixed_rational_cup"]
theorem fundamentalSolutionNormalization_fixedRationalCup
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) :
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
    let BQ : LinearMap.BilinForm ℚ H :=
      (LinearMap.mul ℚ H).compr₂ rationalIntegrationH
    let powers : ℕ → Fin (n + 2) → ℕ := fun b i =>
      if i = Fin.last (n + 1) then b else 0
    1 ≤ n → ∀ (b : ℕ) (w : Fin n → H) (α β : H),
      (descendantCorrelators Y (n + 2) (powers b)).1 0 (Fin.cons α (Fin.snoc w β)) =
        if b = n - 1 then BQ (α * (List.ofFn w).prod) β else 0 :=
  degreeZero_descendantCorrelators_single_power_unconditional Y n

end HodgeAtoms
