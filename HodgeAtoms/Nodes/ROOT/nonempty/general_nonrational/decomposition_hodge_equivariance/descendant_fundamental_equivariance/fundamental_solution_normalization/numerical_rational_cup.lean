module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.fundamental_solution_normalization.fixed_rational_cup

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular
open scoped DirectSum

namespace HodgeAtoms

/-- The numerical-degree-zero rational cup clause of
`fundamental_solution_normalization`, for the concrete numerical descendant
bracket at class zero: with `b` at the last marking only, insertions
`α, w, β` in order, the bracket is the rational cup pairing of
`α * (ordered product of w)` with `β` when `b + 1 = n` (for `n ≥ 1` this is
`b = n - 1`), and zero otherwise. In particular it is zero for every `b`
when `n = 0`, the unstable two-marking case. This is independent of any
choice of multilinear representative of the numerical bracket. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.fundamental_solution_normalization.numerical_rational_cup"]
theorem fundamentalSolutionNormalization_numericalRationalCup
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
    ∀ (b : ℕ) (w : Fin n → H) (α β : H),
      (descendantCorrelators Y (n + 2) (powers b)).2 0 (Fin.cons α (Fin.snoc w β)) =
        if b + 1 = n then BQ (α * (List.ofFn w).prod) β else 0 := by
  intro TY piece H comp N rationalIntegrationH BQ powers b w α β
  classical
  rw [descendantNumericalCorrelator_zero]
  by_cases hb : b + 1 = n
  · have hn1 : 1 ≤ n := by omega
    have hb' : b = n - 1 := by omega
    rw [ite_eq_left hb]
    exact (fundamentalSolutionNormalization_fixedRationalCup Y n hn1 b w α β).trans
      (ite_eq_left hb')
  · rw [ite_eq_right hb]
    by_cases hn0 : n = 0
    · have htwo := descendantCorrelators_two_unstable Y (n + 2) (by omega) (powers b)
      exact (descendantNumericalCorrelator_zero Y (n + 2) (powers b)
        (Fin.cons α (Fin.snoc w β))).symm.trans (congrFun htwo (Fin.cons α (Fin.snoc w β)))
    · have hn1 : 1 ≤ n := by omega
      have hb' : ¬ b = n - 1 := by omega
      exact (fundamentalSolutionNormalization_fixedRationalCup Y n hn1 b w α β).trans
        (ite_eq_right hb')

end HodgeAtoms
