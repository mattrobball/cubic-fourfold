module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
public import Mathlib.Data.Finset.Functor
public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Finset.Interval

public section

open AlgebraicTopology AlgebraicGeometry CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The numerical primary correlator can be evaluated using any finite enumeration of its
represented homology classes. -/
theorem numericalPrimaryCorrelator_eq_sum
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (s : Finset (Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)))
    (hs : ∀ β, β ∈ s ↔ β ∈ representedStableMapHomologyClasses Y.over d)
    (γ : Fin n → ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) :
    numericalPrimaryCorrelator Y n d γ = ∑ β ∈ s, primaryCorrelator Y n β γ := by
  classical
  have hFinset : s = (representedStableMapHomologyClasses_finite Y d).toFinset :=
    Finset.ext fun β => (hs β).trans (Set.Finite.mem_toFinset _).symm
  subst s
  simp only [numericalPrimaryCorrelator, sum_apply]

end HodgeAtoms
