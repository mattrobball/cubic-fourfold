module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.formula.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.pairing.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.formula.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.pairing.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- The defining formula for the descendant cycle dimension. -/
theorem descendantCycleDim_eq (Y : SmoothProjectiveComplexVariety) (n : ℕ) (b : Fin n → ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    descendantCycleDim Y n b β =
      let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
      letI : SmoothOfRelativeDimension hd.choose Y.structureMap := hd.choose_spec
      (hd.choose : ℤ) + (tangentFirstChernClass Y.over hd.choose).2.2 β + (n : ℤ) - 3 -
        ∑ i : Fin n, (b i : ℤ) := by
  unfold descendantCycleDim
  rfl

/-- The defining formula for the descendant pairing. -/
theorem descendantPairing_eq
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (d : ℕ)
    (γ : Fin n → ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r))
    (z : Stack.rationalChowGroup (Stack.stableMapDMRealization Y n β).X (d : ℤ)) :
    descendantPairing Y n β d γ z =
      mixedKroneckerPairing ℚ (TopCat.of (ComplexPoint (schemePower Y.over n))) (2 * d)
        ((externalCupProduct ℚ n (Stack.schemePowerProjTop Y.over n) γ) (2 * d))
        (Stack.evaluationCycleClass Y n β d z) := by
  unfold descendantPairing
  rfl

end HodgeAtoms
