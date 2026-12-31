module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator
import HodgeAtoms.Blueprint.Attr
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Interval
import Mathlib.Topology.List

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- For a family of additive groups indexed by degree, three homogeneous elements arranged as a
dependent family over `Fin 3`: reading it directly gives `(x, y, z)`, and reading it through the
transposition of the last two indices gives `(x, z, y)`. -/
theorem swapThreeHomogeneous {H : ℕ → Type} [∀ r, AddCommMonoid (H r)] (a b c : ℕ)
    (x : H a) (y : H b) (z : H c) :
    ∃ γ : ∀ i : Fin 3, H ((![a, b, c] : Fin 3 → ℕ) i),
      (fun i => DirectSum.of H ((![a, b, c] : Fin 3 → ℕ) (Equiv.swap (1 : Fin 3) 2 i))
          (γ (Equiv.swap (1 : Fin 3) 2 i))) =
        ![DirectSum.of H a x, DirectSum.of H c z, DirectSum.of H b y] ∧
      (fun i => DirectSum.of H ((![a, b, c] : Fin 3 → ℕ) i) (γ i)) =
        ![DirectSum.of H a x, DirectSum.of H b y, DirectSum.of H c z] := by
  let γ : ∀ i : Fin 3, H ((![a, b, c] : Fin 3 → ℕ) i) := fun i =>
    match i with
    | ⟨0, _⟩ => x
    | ⟨1, _⟩ => y
    | ⟨2, _⟩ => z
  have hσ0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have hσ1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have hσ2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  refine ⟨γ, ?_, ?_⟩
  · funext i
    fin_cases i
    · exact congrArg (fun t => DirectSum.of H ((![a, b, c] : Fin 3 → ℕ) t) (γ t)) hσ0
    · exact congrArg (fun t => DirectSum.of H ((![a, b, c] : Fin 3 → ℕ) t) (γ t)) hσ1
    · exact congrArg (fun t => DirectSum.of H ((![a, b, c] : Fin 3 → ℕ) t) (γ t)) hσ2
  · funext i
    fin_cases i <;> rfl

/-- The numerical three-point correlator of homogeneous classes of even degree does not change
when its last two insertions are exchanged. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.correlator_swap"]
theorem numericalPrimaryCorrelator_swap_even
    (Y : SmoothProjectiveComplexVariety)
    (δ : effectiveNumericalCurveClasses Y.structureMap)
    (a b c : ℕ) (ha : Even a) (hb : Even b) (hc : Even c)
    (x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) a))
    (y : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) b))
    (z : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) c)) :
    numericalPrimaryCorrelator Y 3 δ
        ![DirectSum.of (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) a x,
          DirectSum.of (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) c z,
          DirectSum.of (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) b y] =
      numericalPrimaryCorrelator Y 3 δ
        ![DirectSum.of (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) a x,
          DirectSum.of (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) b y,
          DirectSum.of (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) c z] := by
  let H : ℕ → Type := fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
    (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
  obtain ⟨γ, hleft, hright⟩ := swapThreeHomogeneous (H := H) a b c x y z
  have hev : ∀ t : Fin 3, ¬ Odd ((((![a, b, c] : Fin 3 → ℕ) t : ℕ)) : ℤ) := by
    intro t
    rw [Int.not_odd_iff_even, Int.even_coe_nat]
    fin_cases t
    · exact ha
    · exact hb
    · exact hc
  have hsign : bulkKoszulSign (fun i => (((![a, b, c] : Fin 3 → ℕ) i : ℕ) : ℤ))
      (Equiv.swap (1 : Fin 3) 2) = 1 := by
    unfold bulkKoszulSign
    simp only [hev, false_and, and_false, if_false, Finset.sum_const_zero, pow_zero]
  unfold numericalPrimaryCorrelator
  rw [MultilinearMap.sum_apply, MultilinearMap.sum_apply]
  refine Finset.sum_congr rfl fun β _ => ?_
  have h : primaryCorrelator Y 3 β
        (fun i => DirectSum.of H ((![a, b, c] : Fin 3 → ℕ) (Equiv.swap (1 : Fin 3) 2 i))
          (γ (Equiv.swap (1 : Fin 3) 2 i))) =
      (bulkKoszulSign (fun i => (((![a, b, c] : Fin 3 → ℕ) i : ℕ) : ℤ))
        (Equiv.swap (1 : Fin 3) 2) : ℂ) *
        primaryCorrelator Y 3 β (fun i => DirectSum.of H ((![a, b, c] : Fin 3 → ℕ) i) (γ i)) :=
    (marking_symmetry Y 3 β (Equiv.swap (1 : Fin 3) 2)).2.1 ![a, b, c] γ
  rw [hsign, Int.cast_one, one_mul, hleft, hright] at h
  exact h

end HodgeAtoms
