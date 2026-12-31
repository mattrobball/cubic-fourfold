module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.iritani_center_ramified_gaussian_coefficient
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import HodgeAtoms.Nodes.«def».iritani.center_stationary_sum_symmetric
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.center_stationary_prescription.finite_coefficient_support.v1.child1_coeff_moment

@[expose] public noncomputable section

namespace HodgeAtoms

/-- Every ramified coefficient is symmetric in the formal roots of the normal
bundle, including when the input has a pole. -/
@[blueprint "center_gaussian_symmetric_coefficients"]
theorem centerGaussianSymmetricCoefficients {R : Type*} [CommRing R] [Algebra ℂ R]
    [Algebra ℚ R] [IsScalarTower ℚ ℂ R] (r : ℕ) (hr : 2 ≤ r) (j : Fin (r - 1))
    (z : Rˣ) (f : LaurentSeries R) (k : ℤ) :
    let C : R →+* MvPolynomial (Fin r) R := MvPolynomial.C
    ((iritaniCenterRamifiedGaussianCoefficient r hr j (Units.map C.toMonoidHom z)
      MvPolynomial.X (f.map C)).coeff k).IsSymmetric := by
  dsimp only
  rw [centerStationaryRamifiedCoefficientFinsum r hr j z f k]
  exact centerStationarySumSymmetric r j z f k

end HodgeAtoms
