module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.bulk_correlator_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.numerical_bulk_series_coefficient
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.ZMod.Units

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped Classical DirectSum TensorProduct

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

/-- The coefficient of the three-point bulk correlator series at a total degree, an admissible
bulk profile and a numerical curve class: the signed correlator sum in the series' own degree,
and zero in every other degree. -/
@[blueprint "bulk_correlator_series_coefficient"]
theorem bulkCorrelatorSeries_coefficient
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
    (a b k : Fin (L + 1)) (w : ℤ)
    (K : {I : Fin (L + 1) →₀ ℕ // ∀ j, (deg j : ZMod 2) = 1 → I j ≤ 1})
    (curve : effectiveNumericalCurveClasses Y.over.hom) :
    numericalBulkSeriesCoefficient Y A hA L φ deg hφ hunit
        (bulkCorrelatorSeries Y A hA L φ deg hφ hunit a b k) w K curve =
      if w = (deg a : ℤ) + deg b + deg k - 2 * (TopologicalSpace.dim Y.over.left : ℤ) then
        bulkCoefficient (fun t => (deg t : ℤ))
          (fun m ℓ => numericalPrimaryCorrelator Y (3 + m) curve
            (fun t => bulkCorrelatorInsertion Y (fun s => φ s) (Fin.append ![a, b, k] ℓ t)))
          (fun (m : ℕ) (ℓ : Fin m → Fin (L + 1)) => ((-1 : ℤˣ) ^ (∑ t : Fin m, deg (ℓ t) *
          (deg a + deg b + deg k + ∑ u ∈ Finset.univ.filter (· < t), deg (ℓ u))))) K.1
      else 0 := by
  have hCoeff : bulkCorrelatorCoefficient Y (fun s => φ s) deg hφ a b k curve K.1 =
      bulkCoefficient (fun t => (deg t : ℤ))
        (fun m ℓ => numericalPrimaryCorrelator Y (3 + m) curve
          (fun t => bulkCorrelatorInsertion Y (fun s => φ s) (Fin.append ![a, b, k] ℓ t)))
        (fun (m : ℕ) (ℓ : Fin m → Fin (L + 1)) => ((-1 : ℤˣ) ^ (∑ t : Fin m, deg (ℓ t) *
        (deg a + deg b + deg k + ∑ u ∈ Finset.univ.filter (· < t), deg (ℓ u))))) K.1 := by
    show bulkCoefficient (fun t => (deg t : ℤ))
      (fun m ℓ => numericalPrimaryCorrelator Y (3 + m) curve
        (Fin.append ![bulkCorrelatorInsertion Y (fun s => φ s) a,
          bulkCorrelatorInsertion Y (fun s => φ s) b,
          bulkCorrelatorInsertion Y (fun s => φ s) k]
          (fun x => bulkCorrelatorInsertion Y (fun s => φ s) (ℓ x))))
      (fun (m : ℕ) (ℓ : Fin m → Fin (L + 1)) => ((-1 : ℤˣ) ^ (∑ t : Fin m, deg (ℓ t) *
      (deg a + deg b + deg k + ∑ u ∈ Finset.univ.filter (· < t), deg (ℓ u))))) K.1 = _
    congr 1
    funext m ℓ
    congr 1
    funext t
    induction t using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      fin_cases i <;> rfl
    | right i =>
      simp only [Fin.append_right]
  unfold numericalBulkSeriesCoefficient bulkCorrelatorSeries signedCoefficientFamily
  dsimp only [id]
  split_ifs with h
  · subst h
    rw [DirectSum.of_eq_same]
    exact hCoeff
  · rw [DirectSum.of_eq_of_ne _ _ _ h]
    rfl

end HodgeAtoms
