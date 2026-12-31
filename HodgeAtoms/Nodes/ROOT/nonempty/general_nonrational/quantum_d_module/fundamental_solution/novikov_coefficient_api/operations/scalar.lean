module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.novikov_bulk_substitution.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.qdm_coefficients_scalar

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_coefficient_api.operations.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped Classical DirectSum

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

variable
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
    (x : actualZBulkSeriesRing Y A hA L φ deg hφ hunit)

local notation "Λ" => novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) A hA
local notation "nvPieces" => actualNovikovPieces Y A hA
local notation "δ" => (fun i => 2 - (deg i : ℤ))
local notation "ε" => (fun i => (deg i : ZMod 2))
local notation "laws" => actualNovikovGradedAlgebra_spec Y A hA L φ deg hφ hunit
local notation "eqR" => actualZBulkSeriesRing_eq_actualNovikovPieces Y A hA L φ deg hφ hunit
local notation "κ" => actualZBulkSignedNovikovCoefficient Y A hA L φ deg hφ hunit

/-- A complex scalar on the left scales each signed Novikov coefficient. -/
theorem actualZBulkSignedNovikovCoefficient_scalar_mul (c : ℂ) :
    κ w m (actualZBulkSeriesRingScalar Y A hA L φ deg hφ hunit c * x) =
      c * κ w m x := by
  let _ := actualNovikovGradedAlgebra Y A hA L φ deg hφ hunit
  have hc : algebraMap ℂ Λ c ∈ nvPieces 0 := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (SetLike.one_mem_graded nvPieces)
  have cast_mul (U V : RingCat) (h : U = V) (a b : U) :
      (h ▸ (a * b) : V) = (h ▸ a) * (h ▸ b) := by subst h; rfl
  rw [actualZBulkSignedNovikovCoefficient_read, actualZBulkSignedNovikovCoefficient_read,
    cast_mul _ _ eqR, actualZBulkSeriesRingScalar_eq,
    zBulkSeriesCoefficient_mul_degree_zero (R := Λ) nvPieces δ ε laws.1 laws.2 _ hc, ← Algebra.smul_def]
  exact TauCeti.NovikovSeries.coeff_smul c _ _

end HodgeAtoms
