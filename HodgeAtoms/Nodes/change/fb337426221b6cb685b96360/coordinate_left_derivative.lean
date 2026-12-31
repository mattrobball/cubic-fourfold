module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Algebra.GroupWithZero.Nat

public noncomputable section

namespace HodgeAtoms

/-- The left derivative in the coordinate `t_j` of a family of coefficients, standing on the right, of
the ordered monomials in coordinates `t_i` of the given degrees: the coefficient of `t^m` is the
multiplier of the left derivative at `m` times the coefficient of `t^m t_j`. -/
@[blueprint "coordinate_left_derivative"]
def coordinateLeftDerivative {I R : Type*} [LinearOrder I] [AddCommGroup R] (degree : I → ℤ)
    (j : I) (f : (I →₀ ℕ) → R) : (I →₀ ℕ) → R := fun m =>
  fourierLeftBulkCoefficient degree j m • f (m + Finsupp.single j 1)

end HodgeAtoms
