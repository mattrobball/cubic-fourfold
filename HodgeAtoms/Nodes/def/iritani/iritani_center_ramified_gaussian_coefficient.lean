module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani_center_formal_gaussian_prescription
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
public import TauCeti.RingTheory.LaurentSeries.Rescale

@[expose] public noncomputable section

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

/-- The prefactor-removed center Gaussian in the specified branch variable
q^(-1/(r-1)), after the even contraction and critical-value rescaling. -/
@[blueprint "iritani_center_ramified_gaussian_coefficient"]
def iritaniCenterRamifiedGaussianCoefficient {R : Type*} [CommRing R] [Algebra ℂ R]
    [Algebra ℚ R] [IsScalarTower ℚ ℂ R] (r : ℕ) (hr : 2 ≤ r) (j : Fin (r - 1))
    (z : Rˣ) (roots : Fin r → R) (f : LaurentSeries R) : LaurentSeries R := by
  have hrC : (r : ℂ) ≠ 1 := by exact_mod_cast (show r ≠ 1 by omega)
  let scale := Units.mk0 ((1 - (r : ℂ)) * lambdaPhase r j)
    (mul_ne_zero (sub_ne_zero.mpr hrC.symm) (Complex.exp_ne_zero _))
  let normalized := iritaniCenterFormalGaussianPrescription r hr z roots 1 f
  exact TauCeti.LaurentSeries.rescale (Units.map (algebraMap ℂ R).toMonoidHom scale⁻¹)
    (LaurentSeries.contract 2 normalized 0)

end HodgeAtoms
