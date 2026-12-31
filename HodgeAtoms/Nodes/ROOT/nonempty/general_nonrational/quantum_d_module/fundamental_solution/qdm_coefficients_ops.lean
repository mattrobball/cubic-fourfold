module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.novikov_bulk_substitution.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped Classical DirectSum

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- At fixed total degree and signed label, Novikov coefficient extraction is additive. -/
theorem actualZBulkSignedNovikovCoefficient_add
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n)))
    (deg : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (deg i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Y.over))))
    (w : ℤ)
    (m : (ℕ × effectiveNumericalCurveClasses Y.structureMap) ×
      (({i : Fin (L + 1) // Even (deg i)} →₀ ℕ) × Finset {i : Fin (L + 1) // Odd (deg i)}))
    (x y : actualZBulkSeriesRing Y A hA L φ deg hφ hunit) :
    actualZBulkSignedNovikovCoefficient Y A hA L φ deg hφ hunit w m (x + y) =
      actualZBulkSignedNovikovCoefficient Y A hA L φ deg hφ hunit w m x +
      actualZBulkSignedNovikovCoefficient Y A hA L φ deg hφ hunit w m y := by
  have readCoeff := fun u => actualZBulkSignedNovikovCoefficient_spec
    Y A hA L φ deg hφ hunit w m u (zBulkSignedExponent deg m) rfl
  simp only [readCoeff, dite_eq_left (zBulkSignedExponent_admissible deg m)]
  exact TauCeti.NovikovSeries.coeff_add _ _ _

end HodgeAtoms
