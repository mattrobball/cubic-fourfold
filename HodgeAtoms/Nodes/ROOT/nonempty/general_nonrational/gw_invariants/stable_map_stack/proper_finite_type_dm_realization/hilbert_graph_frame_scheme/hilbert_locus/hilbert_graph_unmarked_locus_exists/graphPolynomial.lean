module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.VecNotation

public section

namespace HodgeAtoms.HilbertGraph

/-- The affine-linear graph polynomial with coefficients in an arbitrary commutative
semiring. -/
@[blueprint "HodgeAtoms.HilbertGraph.graphPolynomial"]
noncomputable def graphPolynomial {R : Type*} [CommSemiring R] (e d : ℕ) :
    MvPolynomial (Fin 2) R :=
  MvPolynomial.C (e : R) * MvPolynomial.X (0 : Fin 2) +
    MvPolynomial.C (d : R) * MvPolynomial.X (1 : Fin 2) +
    MvPolynomial.C (1 : R)

/-- Evaluating the affine-linear graph polynomial at a pair of rational numbers. -/
theorem graphPolynomial_eval (e d : ℕ) (x y : ℚ) :
    (graphPolynomial (R := ℚ) e d).eval ![x, y] =
      (e : ℚ) * x + (d : ℚ) * y + 1 := by
  simp [graphPolynomial]

end HodgeAtoms.HilbertGraph
