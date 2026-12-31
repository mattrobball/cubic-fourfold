module

public import HodgeAtoms.Nodes.«def».qrr_flow.unstable.api
import HodgeAtoms.Nodes.«def».qrr_flow.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.unstable_primary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.no_points_of_no_complex_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.degree_zero_unstable_no_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators.fiber_zero

/-!
# The unstable degree-zero component of the flow twisted correlators

For fewer than three markings and numerical class zero there is no genus-zero stable map, so the
virtual fundamental class of the realization stack vanishes in every degree and the numerical-class
flow correlator vanishes (the `n ≤ 2`, `d = 0` clause of `qrr_correlator_flow`).
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped BigOperators

namespace HodgeAtoms

open HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)

/-- The degree-zero unstable component (`n ≤ 2`, `d = 0`) of the numerical-class flow
twisted correlator vanishes. -/
theorem qrrFlowTwistedCorrelator_snd_unstable
    (F : SmoothProjectiveComplexVariety) (W : Finset ℤ) (hW : 0 ∉ W)
    (V : W → FiniteLocallyFreeSheaf F.scheme) (n : ℕ) (hn : n ≤ 2)
    (k : Fin n → ℕ) (a : Fin n → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) :
    (qrrFlowTwistedCorrelator F W hW V n k).2 0 a = 0 := by
  classical
  have hPoints : IsEmpty (Stack.StackPoints (Stack.stableMapDMRealization F n 0).X) :=
    stableMap_points_empty_of_no_complex_family F n 0
      (degreeZero_unstable_no_complex_family F n (by omega))
  have hVirtual : ∀ m : ℤ, virtualFundamentalClass F n 0 m = 0 := fun m => by
    have := rationalChowGroup_subsingleton_of_isEmpty (Stack.stableMapDMRealization F n 0).X m
    exact Subsingleton.elim _ _
  rw [qrrFlowTwistedCorrelator_snd_apply_eq_sum F W hW V n k 0 a, fiber_zero F,
    Finset.sum_singleton]
  have hcycle : ∀ j r : ℕ,
      qrrFlowTwistedEvaluationCyclePart F W hW V n 0 k j r = 0 :=
    fun j r => qrrFlowTwistedEvaluationCyclePart_eq_zero_of_virtualFundamentalClass_zero
      F W hW V n 0 k j r hVirtual
  rw [qrrFlowTwistedCorrelator_fst_expand]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun r _ => ?_
  simp only [hcycle j r, map_zero, LinearMap.zero_comp, LinearMap.zero_apply]

end HodgeAtoms
