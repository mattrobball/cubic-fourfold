module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.novikov_bulk_substitution.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.z_bulk_series_operations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.qdm_coefficients_z
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.qdm_coefficients_profile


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

/-- Multiplying by z raises the weight by two and the loop power by one. -/
theorem actualZBulkSignedNovikovCoefficient_mul_z :
    letI := actualNovikovGradedAlgebra Y A hA L φ deg hφ hunit
    let z := (zBulkSeriesOperations (R := Λ) nvPieces δ ε laws.1 laws.2).2.1 ⊥
    let zx : actualZBulkSeriesRing Y A hA L φ deg hφ hunit :=
      Eq.rec (motive := fun (U : RingCat) _ => (U : Type)) (z * (eqR ▸ x)) (eqR).symm
    κ (w + 2) ((m.1.1 + 1, m.1.2), m.2) zx = κ w m x ∧
      κ w ((0, m.1.2), m.2) zx = 0 := by
  let _ := actualNovikovGradedAlgebra Y A hA L φ deg hφ hunit
  intro z zx
  have cancel (U V : RingCat) (e : U = V) (a : V) : (e ▸ (e.symm ▸ a : U) : V) = a := by
    subst e
    rfl
  have hzx : (eqR ▸ zx) = z * (eqR ▸ x) := cancel _ _ eqR _
  constructor
  · rw [actualZBulkSignedNovikovCoefficient_read, actualZBulkSignedNovikovCoefficient_read,
      hzx, zBulkSeriesCoefficient_mul_coordinate_bot, zBulkSignedExponent_bot,
      ite_eq_right (Nat.succ_ne_zero m.1.1), add_sub_cancel_right]
    simp only [zBulkSignedExponent_pred_bot deg m m.1.1]
  · rw [actualZBulkSignedNovikovCoefficient_read, hzx,
      zBulkSeriesCoefficient_mul_coordinate_bot, zBulkSignedExponent_bot, ite_eq_left rfl]
    exact TauCeti.NovikovSeries.coeff_zero _

end HodgeAtoms
