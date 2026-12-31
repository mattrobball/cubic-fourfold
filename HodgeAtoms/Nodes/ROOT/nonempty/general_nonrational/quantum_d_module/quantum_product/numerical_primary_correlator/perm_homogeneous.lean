module

import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.scalar

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- Permuting homogeneous insertions in the numerical primary correlator multiplies
the value by their Koszul sign. -/
theorem numericalPrimaryCorrelator_perm_homogeneous
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (δ : effectiveNumericalCurveClasses Y.structureMap)
    (σ : Equiv.Perm (Fin n)) (r : Fin n → ℕ)
    (γ : ∀ i, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (r i))) :
    numericalPrimaryCorrelator Y n δ (fun i => DirectSum.of _ (r (σ i)) (γ (σ i))) =
      (bulkKoszulSign (fun i => (r i : ℤ)) σ : ℂ) *
        numericalPrimaryCorrelator Y n δ (fun i => DirectSum.of _ (r i) (γ i)) := by
  classical
  let hFinite := representedStableMapHomologyClasses_finite Y δ
  rw [numericalPrimaryCorrelator_eq_sum Y n δ hFinite.toFinset
      (fun _ => Set.Finite.mem_toFinset hFinite)
      (fun i => DirectSum.of _ (r (σ i)) (γ (σ i))),
    numericalPrimaryCorrelator_eq_sum Y n δ hFinite.toFinset
      (fun _ => Set.Finite.mem_toFinset hFinite)
      (fun i => DirectSum.of _ (r i) (γ i)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  exact primaryCorrelator_perm_homogeneous Y n β σ r γ

end HodgeAtoms
