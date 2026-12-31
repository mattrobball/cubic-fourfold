module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.independence_polynomial_iff

@[expose] public section

open MvPolynomial Matrix

namespace HodgeAtoms

/-- The independence of the six rows is one determinant. Let `a + b = 4`, so the
`(a+1)+(b+1)` rows of a pair `(M, N)` together form six vectors in `ℂ⁶`. Outside the
zero set of the determinant of the stacked `6×6` matrix, they are linearly independent. -/
@[blueprint "ROOT.nonempty.general_nonrational.line_counts.incidence_independence_polynomial"]
theorem incidence_independence_polynomial (a b : ℕ) (hab : a + b = 4) :
    ∃ D : MvPolynomial ((Fin (a + 1) × Fin 6) ⊕ (Fin (b + 1) × Fin 6)) ℂ, D ≠ 0 ∧
      ∀ (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ),
        MvPolynomial.eval (Sum.elim (fun p ↦ M p.1 p.2) (fun p ↦ N p.1 p.2)) D ≠ 0 →
        LinearIndependent ℂ (Sum.elim M.row N.row) := by
  obtain ⟨D, hD, hDind⟩ := independence_polynomial_iff a b hab
  exact ⟨D, hD, fun M N hMN => (hDind M N).mpr hMN⟩

end HodgeAtoms
