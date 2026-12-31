module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.Polynomial.Basic

public noncomputable section

open scoped TensorProduct

namespace HodgeAtoms

/-- For a commutative ring `R`, an `R`-module `V`, an index type `ι` with integer weight
function `w : ι → ℤ`, a polynomial degree `k : ℕ`, and an even-variable multi-index
`e : {α : ι // Even (w α)} →₀ ℕ`, the `R`-linear map extracting the `(X^k, x^e)` coefficient
from `V ⊗[R] (MvPowerSeries {α : ι // Even (w α)} (Polynomial R) ⊗[R] ExteriorAlgebra R ({α : ι // Odd (w α)} →₀ R))`
into `V ⊗[R] ExteriorAlgebra R ({α : ι // Odd (w α)} →₀ R)`. -/
@[blueprint "super_poly_series_coeff_map"]
def superPolySeriesCoeffMap (R : Type*) [CommRing R] (V : Type*) [AddCommGroup V] [Module R V]
    {ι : Type*} (w : ι → ℤ) (k : ℕ) (e : {α : ι // Even (w α)} →₀ ℕ) :
    V ⊗[R] (MvPowerSeries {α : ι // Even (w α)} (Polynomial R) ⊗[R]
      ExteriorAlgebra R ({α : ι // Odd (w α)} →₀ R)) →ₗ[R]
      V ⊗[R] ExteriorAlgebra R ({α : ι // Odd (w α)} →₀ R) :=
  let OddAlg := ExteriorAlgebra R ({α : ι // Odd (w α)} →₀ R)
  let coeffQEven : MvPowerSeries {α : ι // Even (w α)} (Polynomial R) →ₗ[R] R :=
    (Polynomial.lcoeff R k).comp ((MvPowerSeries.coeff e).restrictScalars R)
  LinearMap.lTensor V
    ((TensorProduct.lid R OddAlg).toLinearMap.comp (coeffQEven.rTensor OddAlg))

end HodgeAtoms
