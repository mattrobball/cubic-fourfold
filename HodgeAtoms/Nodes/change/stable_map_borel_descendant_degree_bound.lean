module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes_finite
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.DifferentialObject

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory BigOperators
open HodgeAtoms.Stack HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- Largest possible nonnegative output degree on the represented homology
classes and supports of the insertions. An empty support contributes nothing. -/
@[blueprint "stable_map_borel_descendant_degree_bound"]
def stableMapBorelDescendantDegreeBound (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap) (degrees : Fin n → Finset ℕ) (a : Fin n → ℕ) : ℕ := by
  classical
  exact if ∀ i, (degrees i).Nonempty then
    let top := ∑ i : Fin n, ((degrees i).sup id + 2 * a i)
    (private_decl% (representedStableMapHomologyClasses_finite Y d)).toFinset.sup fun β =>
      ((top : ℤ) - 2 * gwVirtualDimension Y n β).toNat
  else 0

end HodgeAtoms
