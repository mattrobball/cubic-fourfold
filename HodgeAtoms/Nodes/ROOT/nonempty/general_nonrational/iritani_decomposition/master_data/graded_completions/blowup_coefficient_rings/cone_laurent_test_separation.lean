module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Ring.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_laurent_test_separation.laurent_separates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_laurent_test_separation.window_coefficients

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

/-- Surviving scalar Laurent coefficients separate classes of the target level quotient. -/
@[blueprint "cone_laurent_test_separation"]
theorem coneLaurentTestSeparation
    (R : Type) [CommRing R]
    (degZ degA : ℤ)
    (S : Type) [CommRing S] [Algebra R S] (GS : ℤ → Submodule R S)
    (laur : LaurentCompletionPresentation R degZ degA S GS)
    (d : {a : ℕ // 0 < a} → ℕ)
    (M_tgt : Type) [AddCommMonoid M_tgt] (degTgt : M_tgt →+ ℤ) (wtTgt : M_tgt →+ ℝ)
    (tgt : ConeBulkCompletionData R S GS M_tgt degTgt wtTgt d)
    (N : ℕ) (a b : ConePoly[R, S, M_tgt, d])
    (h : ∀ (j : ℕ) (k : ℤ) (q : M_tgt) (mb : BulkIndex[d]),
      wtTgt q < ((N + 1 : ℕ) : ℝ) → ((∀ a : EvenIdx[d], (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧
        (N + 1 < a.1.1 → mb.1 a = 0)) ∧
      (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)) →
      laur.1.2.2 j k (coneTensorCoefficient (S := S) d q mb a) =
        laur.1.2.2 j k (coneTensorCoefficient (S := S) d q mb b)) :
    a - b ∈ tgt.J N := by
  have laurent_separates (s : S) (hs : ∀ (j : ℕ) (k : ℤ), laur.1.2.2 j k s = 0) :
      s = 0 := by
    exact coneLaurentTestSeparation_laurentSeparates R degZ degA S GS laur s hs
  have coefficients_eq (q : M_tgt) (mb : BulkIndex[d])
      (hq : wtTgt q < ((N + 1 : ℕ) : ℝ))
      (hmb : (∀ a : EvenIdx[d], (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧
          (N + 1 < a.1.1 → mb.1 a = 0)) ∧
        (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)) :
      coneTensorCoefficient (S := S) d q mb a = coneTensorCoefficient (S := S) d q mb b := by
    apply sub_eq_zero.mp
    apply laurent_separates
    intro j k
    rw [map_sub, h j k q mb hq hmb, sub_self]
  exact coneLaurentTestSeparation_windowCoefficients R S GS d M_tgt degTgt wtTgt tgt N a b
    coefficients_eq

end HodgeAtoms.BlowupCoefficientRings
