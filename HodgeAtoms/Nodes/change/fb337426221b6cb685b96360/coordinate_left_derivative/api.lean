module

public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.coordinate_left_derivative
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
import all HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.coordinate_left_derivative

public section

namespace HodgeAtoms

/-- Unfolding equation for `coordinateLeftDerivative`: at exponent `m`, it scales `f (m + e_j)`
by `fourierLeftBulkCoefficient degree j m`. -/
theorem coordinateLeftDerivative_apply {I R : Type*} [LinearOrder I] [AddCommGroup R]
    (degree : I → ℤ) (j : I) (f : (I →₀ ℕ) → R) (m : I →₀ ℕ) :
    coordinateLeftDerivative degree j f m =
      fourierLeftBulkCoefficient degree j m • f (m + Finsupp.single j 1) := by
  rfl

end HodgeAtoms
