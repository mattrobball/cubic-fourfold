module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.right_bulk_sign

public section
namespace HodgeAtoms
open TauCeti

/-- Convert the left Fourier derivative of a homogeneous column into the right
partial after any additive coefficient extraction, including at repeated odd indices. -/
theorem descendant_signed_pderiv {J : Type} [LinearOrder J] [Fintype J]
    {R Q : Type} [CommSemiring R] [Ring Q] [Algebra R Q] {σ : Q →ₐ[R] Q}
    (θ : J → ℤ) (p : J → ZMod 2) (hp : ∀ a, Odd (θ a) ↔ p a = 1)
    (x : SuperMvPowerSeries p σ) (f : Q →+ ℂ) (m : J →₀ ℕ) (a : J) (i j : ℕ)
    (hpar : f (x.coeff (m + Finsupp.single a 1)) ≠ 0 →
      (oddDegree p (m + Finsupp.single a 1) : ZMod 2) = i + (j : ZMod 2)) :
    (fourierLeftBulkCoefficient θ a m : ℂ) *
        ((-1 : ℂ) ^ (oddDegree p (m + Finsupp.single a 1) * i) *
          f (x.coeff (m + Finsupp.single a 1))) =
      (-1 : ℂ) ^ (oddDegree p (Finsupp.single a 1) * (j + 1)) *
        ((-1 : ℂ) ^ (oddDegree p m * i) *
          f ((SuperMvPowerSeries.pderiv p σ a x).coeff m)) := by
  rw [SuperMvPowerSeries.coeff_pderiv, ← Nat.cast_add_one, ← nsmul_eq_mul,
    map_nsmul, nsmul_eq_mul, Nat.cast_add_one, Units.smul_def, map_zsmul,
    zsmul_eq_mul, Units.val_pow_eq_pow_val, Int.cast_pow]
  have hu : ((↑(-1 : ℤˣ) : ℤ) : ℂ) = -1 := by simp
  rw [hu]
  by_cases hz : f (x.coeff (m + Finsupp.single a 1)) = 0
  · simp only [hz, mul_zero]
  have hs : OddSquarefree p (m + Finsupp.single a 1) := by
    by_contra hn
    exact hz (by rw [x.coeff_eq_zero_of_not_oddSquarefree hn, map_zero])
  rw [← mul_assoc, descendant_signed_bulk_factor θ p hp m a i j hs (hpar hz)]
  simp only [mul_assoc]
end HodgeAtoms
