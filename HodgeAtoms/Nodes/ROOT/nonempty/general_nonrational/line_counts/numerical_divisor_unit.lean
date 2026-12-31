module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
import HodgeAtoms.Blueprint.Attr
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Interval

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped DirectSum

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- Let `Y` be a smooth connected projective complex variety, `d` an effective numerical curve
class and `D ∈ H²(Y(ℂ), ℂ)` a class whose Kronecker pairing with every integral homology class
represented by a genus-zero stable map of numerical class `d` equals `1`. Then inserting `D`
leaves the numerical genus-zero primary correlator of class `d` unchanged:
`⟨D, γ₁, …, γₙ⟩_{0,n+1,d} = ⟨γ₁, …, γₙ⟩_{0,n,d}`. -/
@[blueprint "ROOT.nonempty.general_nonrational.line_counts.numerical_divisor_unit"]
theorem numericalPrimaryCorrelator_divisor_unit
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (D : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2))
    (hD : ∀ β ∈ representedStableMapHomologyClasses Y.over d,
      ((TopCat.of (ComplexPoint Y.over)).singularKronecker
        (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2 D).hom
        (HodgeAtoms.integralToComplexHomology (ComplexPoint Y.over) 2
          (HodgeAtoms.IntegralKronecker.homologyComparison
            (TopCat.of (ComplexPoint Y.over)) 2 β)) = 1)
    (γ : Fin n → ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) :
    numericalPrimaryCorrelator Y (n + 1) d
        (Fin.cases (DirectSum.lof ℂ ℕ
          (fun r ↦ ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 D) γ) =
      numericalPrimaryCorrelator Y n d γ := by
  unfold numericalPrimaryCorrelator
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have hβ' : β ∈ representedStableMapHomologyClasses Y.over d :=
    (Set.Finite.mem_toFinset _).1 hβ
  have hne : β ≠ 0 := by
    rintro rfl
    have h0 := hD 0 hβ'
    simp at h0
  rw [divisorEquation Y n β hne D γ, hD β hβ', one_mul]

end HodgeAtoms
