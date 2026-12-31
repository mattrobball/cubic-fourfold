module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes.at_arity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes.at_arity.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator.api
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
public import Mathlib.Data.Finset.Functor
public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Finset.Interval

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- In the numerical primary correlator only the homology classes represented at its own
arity contribute to the sum. -/
theorem numericalPrimaryCorrelator_eq_sum_atArity
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (s : Finset (Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)))
    (hs : ∀ β, β ∈ s ↔ β ∈ representedStableMapHomologyClassesAtArity Y.over n d)
    (γ : Fin n → ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) :
    numericalPrimaryCorrelator Y n d γ = ∑ β ∈ s, primaryCorrelator Y n β γ := by
  classical
  let hFinite := representedStableMapHomologyClasses_finite Y d
  rw [numericalPrimaryCorrelator_eq_sum Y n d hFinite.toFinset
    (fun _ => Set.Finite.mem_toFinset hFinite) γ]
  symm
  refine Finset.sum_subset (fun β hβ => Set.Finite.mem_toFinset hFinite |>.mpr
    (representedStableMapHomologyClassesAtArity_subset Y.over n d ((hs β).mp hβ))) ?_
  intro β hβ hNot
  rw [primaryCorrelator_eq_zero_of_not_representedAtArity Y n d β
    ((Set.Finite.mem_toFinset hFinite).mp hβ) (fun h => hNot ((hs β).mpr h)), zero_apply]

end HodgeAtoms
