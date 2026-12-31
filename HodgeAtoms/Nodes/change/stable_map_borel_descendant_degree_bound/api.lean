module

public import HodgeAtoms.Nodes.change.stable_map_borel_descendant_degree_bound
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
import all HodgeAtoms.Nodes.change.stable_map_borel_descendant_degree_bound

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory BigOperators
open HodgeAtoms.Stack HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- The degree bound is at least the degree given by the virtual dimension of a represented class
and degrees in the supports. -/
theorem le_stableMapBorelDescendantDegreeBound (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap) (degrees : Fin n → Finset ℕ) (a : Fin n → ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hβ : β ∈ representedStableMapHomologyClasses Y.over d) (e : Fin n → ℕ)
    (he : ∀ i, e i ∈ degrees i) :
    (∑ i, ((e i : ℤ) + 2 * a i)) - 2 * gwVirtualDimension Y n β ≤
      stableMapBorelDescendantDegreeBound Y n d degrees a := by
  classical
  unfold stableMapBorelDescendantDegreeBound
  rw [ite_eq_left fun i => ⟨e i, he i⟩]
  dsimp only
  have h1 : ∑ i, (e i + 2 * a i) ≤ ∑ i, ((degrees i).sup id + 2 * a i) :=
    Finset.sum_le_sum fun i _ => Nat.add_le_add_right (Finset.le_sup (f := id) (he i)) _
  have h2 := Finset.le_sup (f := fun β =>
    (((∑ i, ((degrees i).sup id + 2 * a i) : ℕ) : ℤ) - 2 * gwVirtualDimension Y n β).toNat)
    ((representedStableMapHomologyClasses_finite Y d).mem_toFinset.mpr hβ)
  have h3 := Int.self_le_toNat
    (((∑ i, ((degrees i).sup id + 2 * a i) : ℕ) : ℤ) - 2 * gwVirtualDimension Y n β)
  have h1' : (∑ i, ((e i : ℤ) + 2 * a i)) ≤ ((∑ i, ((degrees i).sup id + 2 * a i) : ℕ) : ℤ) := by
    exact_mod_cast h1
  have h2' : ((((∑ i, ((degrees i).sup id + 2 * a i) : ℕ) : ℤ) -
      2 * gwVirtualDimension Y n β).toNat : ℤ) ≤ _ := Int.ofNat_le.mpr h2
  exact le_trans (by linarith) h2'

end HodgeAtoms
