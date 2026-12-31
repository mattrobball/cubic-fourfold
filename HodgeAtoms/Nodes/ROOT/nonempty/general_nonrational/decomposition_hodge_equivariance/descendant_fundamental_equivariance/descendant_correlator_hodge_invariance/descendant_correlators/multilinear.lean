module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import Mathlib.LinearAlgebra.Multilinear.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.formula.api

public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- The rational descendant correlator of a fixed homology class is multilinear in the
insertions. -/
theorem descendantCorrelators_one_multilinear (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (b : Fin n → ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    ∃ F : MultilinearMap (RingHom.id ℚ) (fun _ : Fin n => OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ) ℚ,
      ∀ α, F α = (descendantCorrelators Y n b).1 β α := by
  rcases lt_or_ge (descendantCycleDim Y n b β) 0 with hneg | hnn
  · exact ⟨0, fun α => (descendantCorrelators_one_apply_neg Y n b β α hneg).symm⟩
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hnn
    exact ⟨((LinearMap.applyₗ (descendantCycleClass Y n b β k hk)).comp
      ((mixedKroneckerPairing ℚ (TopCat.of (ComplexPoint (schemePower Y.over n))) (2 * k)).comp
        (DirectSum.component ℚ ℕ
          (fun r => ↥((TopCat.of (ComplexPoint (schemePower Y.over n))).singularCohomology
            (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) (2 * k)))).compMultilinearMap
        (externalCupProduct ℚ n (Stack.schemePowerProjTop Y.over n)),
      fun α => (descendantCorrelators_one_apply_ofNat Y n b β α k hk).symm⟩

/-- The rational descendant correlator of a numerical curve class is multilinear in the
insertions. -/
theorem descendantCorrelators_two_multilinear (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (b : Fin n → ℕ) (d : effectiveNumericalCurveClasses Y.structureMap) :
    ∃ F : MultilinearMap (RingHom.id ℚ) (fun _ : Fin n => OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ) ℚ,
      ∀ α, F α = (descendantCorrelators Y n b).2 d α := by
  choose F hF using descendantCorrelators_one_multilinear Y n b
  refine ⟨∑ β ∈ (representedStableMapHomologyClasses_finite Y d).toFinset, F β, fun α => ?_⟩
  rw [_root_.sum_apply, descendantNumericalCorrelator_eq_sum]
  exact Finset.sum_congr rfl fun β _ => hF β α

end HodgeAtoms
