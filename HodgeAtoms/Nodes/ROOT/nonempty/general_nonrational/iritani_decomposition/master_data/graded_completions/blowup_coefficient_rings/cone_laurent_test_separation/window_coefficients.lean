module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Ring.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_laurent_product_test

public section

open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))
local notation "ConePoly[" R ", " S ", " M ", " d "]" =>
  ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d])

/-- If two elements of the cone-and-bulk polynomial algebra have the same cone-tensor
coefficients at every surviving index of level `N`, their difference lies in the level-`N`
ideal. -/
@[blueprint "cone_laurent_test_separation.window_coefficients"]
theorem coneLaurentTestSeparation_windowCoefficients
    (R : Type) [CommRing R]
    (S : Type) [CommRing S] [Algebra R S] (GS : ℤ → Submodule R S)
    (d : {a : ℕ // 0 < a} → ℕ)
    (M_tgt : Type) [AddCommMonoid M_tgt] (degTgt : M_tgt →+ ℤ) (wtTgt : M_tgt →+ ℝ)
    (tgt : ConeBulkCompletionData R S GS M_tgt degTgt wtTgt d)
    (N : ℕ) (a b : ConePoly[R, S, M_tgt, d])
    (h : ∀ (q : M_tgt) (mb : BulkIndex[d]),
      wtTgt q < ((N + 1 : ℕ) : ℝ) → ((∀ a : EvenIdx[d], (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧
        (N + 1 < a.1.1 → mb.1 a = 0)) ∧
      (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)) →
      coneTensorCoefficient (S := S) d q mb a = coneTensorCoefficient (S := S) d q mb b) :
    a - b ∈ tgt.J N := by
  apply mem_level_of_coneTensorCoefficient_eq_zero tgt N (a - b)
  intro q mb hq hb
  rw [map_sub, h q mb hq hb, sub_self]

end HodgeAtoms.BlowupCoefficientRings
