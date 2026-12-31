module
public import HodgeAtoms.Nodes.«def».iritani.iritani_center_ramified_gaussian_coefficient
public import TauCeti.RingTheory.LaurentSeries.Rescale
import all HodgeAtoms.Nodes.«def».iritani.iritani_center_ramified_gaussian_coefficient
public section
namespace HodgeAtoms
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
/-- The coefficient at `m` of the ramified Gaussian coefficient series is the complex
rescaling by `((1-r) * lambdaPhase r j)^(-m)` of the coefficient at `2*m` of the center
formal Gaussian prescription with prefactor `1`. -/
theorem iritaniCenterRamifiedGaussianCoefficient_coeff {R : Type*} [CommRing R]
    [Algebra ℂ R] [Algebra ℚ R] [IsScalarTower ℚ ℂ R] (r : ℕ) (hr : 2 ≤ r)
    (j : Fin (r - 1)) (z : Rˣ) (roots : Fin r → R) (f : LaurentSeries R) (m : ℤ) :
    (iritaniCenterRamifiedGaussianCoefficient r hr j z roots f).coeff m =
      algebraMap ℂ R (((1 - (r : ℂ)) * lambdaPhase r j) ^ (-m)) *
        (iritaniCenterFormalGaussianPrescription r hr z roots 1 f).coeff (2 * m) := by
  unfold iritaniCenterRamifiedGaussianCoefficient
  rw [TauCeti.LaurentSeries.coeff_rescale, LaurentSeries.coeff_contract]
  congr 1
  · rw [← map_zpow, Units.coe_map]
    simp only [RingHom.toMonoidHom_eq_coe, Units.val_zpow_eq_zpow_val,
      Units.val_mk0, inv_zpow, ← zpow_neg]
    rfl
  · congr 1
    simp
end HodgeAtoms
