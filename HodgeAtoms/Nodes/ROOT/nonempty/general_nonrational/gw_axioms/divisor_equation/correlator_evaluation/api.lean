module

import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.evaluationCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
public import Mathlib.Data.Finset.Functor
public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Finset.Interval
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.evaluationCycleClass
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped Classical DirectSum

namespace HodgeAtoms

/-- Homogeneous primary insertions can contribute only in twice the virtual dimension. -/
theorem primaryCorrelator_eq_zero_of_homogeneous_degree
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (r : Fin n → ℕ)
    (γ : ∀ i, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (r i)))
    (h : ((∑ i, r i : ℕ) : ℤ) ≠ 2 * Stack.gwVirtualDimension Y n β) :
    primaryCorrelator Y n β (fun i => DirectSum.lof ℂ ℕ _ (r i) (γ i)) = 0 := by
  have hDegree := (gwInvariants Y).property.2.2.2.1 n β r γ
  rw [(gwInvariants Y).property.1.2.2.2.1] at hDegree
  exact hDegree (by simpa only [Stack.gwVirtualDimension] using h)

/-- Primary insertions vanish when their degree supports contain no tuple of the required total
degree. -/
theorem primaryCorrelator_eq_zero_of_degree_support
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (γ : Fin n → ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
    (h : ∀ r ∈ Fintype.piFinset (fun i => (γ i).support),
      ((∑ i, r i : ℕ) : ℤ) ≠ 2 * Stack.gwVirtualDimension Y n β) :
    primaryCorrelator Y n β γ = 0 := by
  classical
  have hγ : γ = fun i => ∑ r ∈ (γ i).support, DirectSum.of _ r (γ i r) :=
    funext fun i => (DirectSum.sum_support_of (γ i)).symm
  rw [hγ, MultilinearMap.map_sum_finset]
  exact Finset.sum_eq_zero fun r hr =>
    primaryCorrelator_eq_zero_of_homogeneous_degree Y n β r (fun i => γ i (r i))
      (h r (by simpa using hr))

end HodgeAtoms
