module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.normalized_factorization.support_uniqueness

public noncomputable section

open TauCeti

namespace HodgeAtoms

local notation "𝒮(" p "," e ")" =>
  NovikovSeries (SuperMvPowerSeries p (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
    (LaurentSeries (LaurentPolynomial ℂ)))) _ e

/-- If `G = N Ψ⁻¹` is a normalized factorization with `Ψ` of nonnegative loop degrees, and `U`
is a second normalized factor of nonpositive loop degrees whose complement `U⁻¹ G` has
nonnegative loop degrees, then `N = U`. -/
theorem normalizedFactor_eq_of_complement
    {K D : Type*} [Fintype K] [DecidableEq K] [LinearOrder K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ) (G N Ψ U : Matrix K K (𝒮(p, e)))
    (hGN : G = N * Ring.inverse Ψ) (hUnitU : IsUnit U) (hUnitΨ : IsUnit Ψ)
    (hNegU : ∀ i j d m k (z : ℤ), 0 < z →
      (((((U i j).coeff d).coeff m).coeff k).coeff z) = 0)
    (hNegUinv : ∀ i j d m k (z : ℤ), 0 < z →
      (((((Ring.inverse U i j).coeff d).coeff m).coeff k).coeff z) = 0)
    (hNegN : ∀ i j d m k (z : ℤ), 0 < z →
      (((((N i j).coeff d).coeff m).coeff k).coeff z) = 0)
    (hPosC : ∀ i j d m k (z : ℤ), z < 0 →
      ((((((Ring.inverse U * G) i j).coeff d).coeff m).coeff k).coeff z) = 0)
    (hPosΨ : ∀ i j d m k (z : ℤ), z < 0 →
      (((((Ψ i j).coeff d).coeff m).coeff k).coeff z) = 0)
    (hNormU : ∀ i j d m k,
      (((((U i j).coeff d).coeff m).coeff k).coeff 0) =
        (((((1 : Matrix K K (𝒮(p, e))) i j).coeff d).coeff m).coeff k).coeff 0)
    (hNormN : ∀ i j d m k,
      (((((N i j).coeff d).coeff m).coeff k).coeff 0) =
        (((((1 : Matrix K K (𝒮(p, e))) i j).coeff d).coeff m).coeff k).coeff 0) :
    N = U := by
  have hUG : G = U * (Ring.inverse U * G) := by
    rw [← mul_assoc, Ring.mul_inverse_cancel U hUnitU, one_mul]
  have hone := iritaniNormalizedFactorization_comparison p e G N (Ring.inverse Ψ) U
    (Ring.inverse U * G) hGN hUG hUnitU hUnitΨ.ringInverse hNegU hNegUinv hNegN hPosC
    (by rw [Ring.inverse_inverse hUnitΨ]; exact hPosΨ) hNormU hNormN
  calc N = U * (Ring.inverse U * N) := by
        rw [← mul_assoc, Ring.mul_inverse_cancel U hUnitU, one_mul]
    _ = U := by rw [hone, mul_one]

end HodgeAtoms
