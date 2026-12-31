module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.graph.tautological
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.graph.absolute
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.numerical_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_trr_adjacent
import Mathlib.Algebra.Ring.Int.Parity

public section
open AlgebraicGeometry CategoryTheory
namespace HodgeAtoms
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- Interchange adjacent homogeneous complex insertions together with their psi powers. -/
theorem complexDescendantCorrelator_adjacent_swap
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (a b : Fin n) (h : b.val = a.val + 1)
    (D : effectiveNumericalCurveClasses Y.structureMap)
    (p d : Fin n → ℕ)
    (y : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hy : ∀ i, ∃ z, y i = DirectSum.of _ (d i) z) :
    complexDescendantCorrelator Y n p D y =
      (if Odd (d a) ∧ Odd (d b) then (-1 : ℂ) else 1) *
      complexDescendantCorrelator Y n (p ∘ Equiv.swap a b) D (y ∘ Equiv.swap a b) := by
  refine complexDescendantCorrelator_adjacent_swap_of_rational Y n a b h D p d ?_ y hy
  intro γ
  refine descendantCorrelators_two_adjacent_swap_powers_of_curve_equiv Y n a b h d γ D p ?_
  intro β
  let τ := Equiv.swap a b
  let P := Stack.chosenStableMapMarkedCotangentPresentation Y n β
    (Stack.stableMapDMRealization_dm Y n β).1
  obtain ⟨ρ, hρ, hπ, hσ⟩ := Stack.exists_relabel_tautologicalCurve Y n β τ
  exact Stack.StableMapMarkedCotangentPresentation.relabel_of_slice Y n β τ P ρ hρ hπ hσ

end HodgeAtoms
