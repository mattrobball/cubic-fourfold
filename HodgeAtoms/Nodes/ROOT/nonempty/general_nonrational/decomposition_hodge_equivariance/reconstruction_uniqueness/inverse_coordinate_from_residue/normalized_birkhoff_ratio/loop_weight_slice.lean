module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.loop_coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.euler_weight_op
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Basic.Complex.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public noncomputable section

namespace HodgeAtoms

set_option quotPrecheck false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Extracting the `z`-th loop coefficient commutes with the diagonal Euler weight operator:
the `z`-th loop coefficient of `eulerWeightOp` applied to a loop-valued series through the
explicit ring map `ℂ →+* LaurentSeries (LaurentPolynomial ℂ)` equals `eulerWeightOp` applied to
the `z`-th loop coefficient through `ℂ →+* LaurentSeries ℂ`. -/
theorem loopEulerWeight_coeff {K D : Type} [LinearOrder K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ) (w : (D × (K →₀ ℕ)) →+ ℂ)
    (x : 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))) (z : ℤ) :
    loopCoeffHom p e z (eulerWeightOp p e
        ((HahnSeries.C : LaurentPolynomial ℂ →+* LaurentSeries (LaurentPolynomial ℂ)).comp
          (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)) w x) =
      eulerWeightOp p e (HahnSeries.C : ℂ →+* LaurentSeries ℂ) w
        (loopCoeffHom p e z x) := by
  apply TauCeti.NovikovSeries.ext
  intro d
  apply TauCeti.SuperMvPowerSeries.ext
  funext m
  apply HahnSeries.ext
  funext k
  rw [loopCoeffHom_coeff, eulerWeightOp_coeff, eulerWeightOp_coeff]
  have hslice : (((loopCoeffHom p e z x).coeff d).coeff m).coeff k =
      (((x.coeff d).coeff m).coeff k).coeff z := loopCoeffHom_coeff p e z x d m k
  rw [RingHom.comp_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
    LaurentPolynomial.coeff_C_mul, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
    hslice]

end HodgeAtoms
