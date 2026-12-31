module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators.fiber_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators.three_point_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators.big_n_vanishing
public import Mathlib.Data.Fin.Tuple.Basic
import HodgeAtoms.Blueprint.Attr
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Interval
public import Mathlib.LinearAlgebra.SpecialLinearGroup
import TauCeti.Topology.Algebra.ConstMulAction

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- For numerical curve class zero, the three-point genus-zero primary invariant is
the integral of the triple cup product. The invariants with more markings vanish. -/
@[blueprint "ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators"]
theorem degree_zero_primary_correlators
    (Y : SmoothProjectiveComplexVariety) (N : ℕ)
    [SmoothOfRelativeDimension N Y.structureMap] :
    let T := TopCat.of (ComplexPoint Y.over)
    let H : ℕ → Type := fun r =>
      ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
    letI : DirectSum.GSemiring H := singularCohomologyGSemiring T ℂ
    (∀ α β γ : ⨁ r : ℕ, H r,
      numericalPrimaryCorrelator Y 3 0 ![α, β, γ] =
        integration N Y.over
          (DirectSum.lmap (fun r =>
            (cochainModelComparison ℂ T r).symm.toLinearEquiv.toLinearMap)
            (α * β * γ))) ∧
    (∀ n : ℕ, 3 < n → ∀ γ : Fin n → ⨁ r : ℕ, H r,
      numericalPrimaryCorrelator Y n 0 γ = 0) := by
  have hFiber := fiber_zero Y
  have hNumThree : ∀ (α β γ : ⨁ r : ℕ,
      ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)),
      numericalPrimaryCorrelator Y 3 0 ![α, β, γ] =
        primaryCorrelator Y 3 0 ![α, β, γ] := by
    intro α β γ
    simp [numericalPrimaryCorrelator, hFiber]
  have hPrimThree : ∀ (α β γ : ⨁ r : ℕ,
      ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)),
      primaryCorrelator Y 3 0 ![α, β, γ] =
        integration N Y.over
          (DirectSum.lmap (fun r =>
            (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) r).symm.toLinearEquiv.toLinearMap)
            (α * β * γ)) := by
    intro α β γ
    have h := degreeZero_threePoint_correlator Y N ![α, β, γ]
    have hb := three_point_bridge Y N α β γ
    exact h.trans hb
  have hNumBig : ∀ (n : ℕ) (γ : Fin n → ⨁ r : ℕ,
      ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)),
      numericalPrimaryCorrelator Y n (0 : Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses Y.structureMap) γ =
        primaryCorrelator Y n 0 γ := by
    intro n γ
    simp [numericalPrimaryCorrelator, hFiber]
  have hPrimBig : ∀ (n : ℕ), 3 < n → ∀ (γ : Fin n → ⨁ r : ℕ,
      ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)),
      primaryCorrelator Y n 0 γ = 0 := fun n hn γ => big_n_vanishing Y n hn γ
  refine ⟨fun α β γ => ?_, fun n hn γ => ?_⟩
  · rw [hNumThree α β γ, hPrimThree α β γ]
  · rw [hNumBig n γ, hPrimBig n hn γ]

end HodgeAtoms
