module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.center_gaussian_symmetric_coefficients
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

public noncomputable section

namespace HodgeAtoms

/-- Remove the auxiliary roots by the fundamental theorem of symmetric
polynomials and evaluate at the indicated Chern classes in their native order. -/
@[blueprint "center_gaussian_chern_evaluation"]
def centerGaussianChernEvaluation {R : Type*} [CommRing R] [Algebra ℂ R]
    [Algebra ℚ R] [IsScalarTower ℚ ℂ R] (r : ℕ) (hr : 2 ≤ r) (j : Fin (r - 1))
    (z : Rˣ) (chern : Fin r → R) (f : LaurentSeries R) : LaurentSeries R := by
  let C : R →+* MvPolynomial (Fin r) R := MvPolynomial.C
  let s := iritaniCenterRamifiedGaussianCoefficient r hr j (Units.map C.toMonoidHom z)
    MvPolynomial.X (f.map C)
  let invariant (k : ℤ) : MvPolynomial.symmetricSubalgebra (Fin r) R :=
    ⟨s.coeff k, private_decl% (centerGaussianSymmetricCoefficients r hr j z f k)⟩
  let eval := (MvPolynomial.aeval chern).comp
    (MvPolynomial.esymmAlgEquiv (Fin r) R (Fintype.card_fin r)).symm.toAlgHom
  refine ⟨fun k => eval (invariant k), s.isPWO_support.mono ?_⟩
  intro k hk hz
  change eval (invariant k) ≠ 0 at hk
  have h : invariant k = 0 := Subtype.ext (show s.coeff k = 0 from hz)
  exact hk ((congrArg eval h).trans (map_zero eval))

end HodgeAtoms
