module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_gaussian_chern_evaluation
public import HodgeAtoms.Nodes.«def».iritani.iritani_center_ramified_gaussian_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
import HodgeAtoms.Nodes.«def».iritani.center_gaussian_chern_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.iritani_center_ramified_gaussian_coefficient.api
import HodgeAtoms.Nodes.«def».iritani_center_formal_gaussian_prescription.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.weighted_stationary_series_inverse_variable_mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

public section

namespace HodgeAtoms

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

/-- Multiplying the input of the ramified center Gaussian by `λ` (the inverse of the Laurent
variable), for arbitrary roots: the coefficient at `m` becomes `λ_j` times the coefficient at
`m + 1` plus `((m + r/2) z + ρ) / (r - 1)` times the coefficient at `m`, where `ρ` is the sum of
the roots. -/
theorem ramifiedGaussian_inverseLambda_mul {R : Type*} [CommRing R] [Algebra ℂ R]
    [Algebra ℚ R] [IsScalarTower ℚ ℂ R] (r : ℕ) (hr : 2 ≤ r) (j : Fin (r - 1)) (z : Rˣ)
    (roots : Fin r → R) (f : LaurentSeries R) (m : ℤ) :
    (iritaniCenterRamifiedGaussianCoefficient r hr j z roots
        (HahnSeries.single (-1) 1 * f)).coeff m =
      algebraMap ℂ R (lambdaPhase r j) *
        (iritaniCenterRamifiedGaussianCoefficient r hr j z roots f).coeff (m + 1) +
      (algebraMap ℂ R (((m : ℂ) + (r : ℂ) / 2) / ((r : ℂ) - 1)) * (z : R) +
        algebraMap ℂ R (1 / ((r : ℂ) - 1)) * ∑ i, roots i) *
          (iritaniCenterRamifiedGaussianCoefficient r hr j z roots f).coeff m := by
  have hsum : (∑ i : Option (Fin r),
      (((fun i : Option (Fin r) => i.elim 1 (fun _ => -1)) i : ℚˣ) : ℚ)) = 1 - (r : ℚ) := by
    simp [Fintype.sum_option, sub_eq_add_neg]
  have hr1 : (r : ℚ) ≠ 1 := by exact_mod_cast (show r ≠ 1 by omega)
  have hc : (∑ i : Option (Fin r),
      (((fun i : Option (Fin r) => i.elim 1 (fun _ => -1)) i : ℚˣ) : ℚ)) ≠ 0 := by
    rw [hsum]
    exact sub_ne_zero.mpr hr1.symm
  have hrC : (r : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show r ≠ 1 by omega))
  have hrC' : 1 - (r : ℂ) ≠ 0 := by
    intro h
    exact hrC (by linear_combination -h)
  have hlam : lambdaPhase r j ≠ 0 := Complex.exp_ne_zero _
  have hroots : (∑ i : Option (Fin r), i.elim 0 roots) = ∑ i, roots i := by
    simp [Fintype.sum_option]
  have hQ : ∀ q : ℚ, algebraMap ℚ R q = algebraMap ℂ R (q : ℂ) := by
    intro q
    rw [IsScalarTower.algebraMap_apply ℚ ℂ R, eq_ratCast]
  have h := weightedStationaryGaussianSeries_inverseVariableMul
    (fun i : Option (Fin r) => i.elim 1 (fun _ => -1))
    (fun i : Option (Fin r) => i.elim 0 roots) hc z f (2 * m)
  rw [hsum, hroots, hQ, hQ, Fintype.card_option, Fintype.card_fin] at h
  simp only [iritaniCenterRamifiedGaussianCoefficient_coeff,
    iritaniCenterFormalGaussianPrescription_eq r hr z roots 1 _ hc, one_mul]
  rw [show 2 * (m + 1) = 2 * m + 2 by ring]
  set G := weightedStationaryGaussianSeries
    (fun i : Option (Fin r) => i.elim 1 (fun _ => -1))
    (fun i : Option (Fin r) => i.elim 0 roots) hc z f
  set Gx := (weightedStationaryGaussianSeries
    (fun i : Option (Fin r) => i.elim 1 (fun _ => -1))
    (fun i : Option (Fin r) => i.elim 0 roots) hc z (HahnSeries.single (-1) 1 * f)).coeff (2 * m)
  set s : ℂ := (1 - (r : ℂ)) * lambdaPhase r j with hs
  have hs0 : s ≠ 0 := mul_ne_zero hrC' hlam
  have e : algebraMap ℂ R ((1 - (r : ℂ))⁻¹) * algebraMap ℂ R ((1 - (r : ℚ) : ℚ) : ℂ) = 1 := by
    have hcast : ((1 - (r : ℚ) : ℚ) : ℂ) = 1 - (r : ℂ) := by push_cast; ring
    rw [hcast, ← map_mul, inv_mul_cancel₀ hrC', map_one]
  have h1 : algebraMap ℂ R (lambdaPhase r j) * algebraMap ℂ R (s ^ (-(m + 1))) =
      algebraMap ℂ R (s ^ (-m)) * algebraMap ℂ R ((1 - (r : ℂ))⁻¹) := by
    rw [← map_mul, ← map_mul]
    congr 1
    rw [show -(m + 1) = -m + -1 by ring, zpow_add₀ hs0, zpow_neg_one, hs]
    field_simp
  have h2 : algebraMap ℂ R ((1 - (r : ℂ))⁻¹) *
      algebraMap ℂ R (((((2 * m : ℤ) : ℚ) + ((r + 1 : ℕ) : ℚ) - 1) / 2 : ℚ) : ℂ) +
        algebraMap ℂ R (((m : ℂ) + (r : ℂ) / 2) / ((r : ℂ) - 1)) = 0 := by
    rw [← map_mul, ← map_add, ← map_zero (algebraMap ℂ R)]
    congr 1
    push_cast
    rw [show (1 - (r : ℂ)) = -((r : ℂ) - 1) by ring, inv_neg]
    field_simp
    ring
  have h3 : algebraMap ℂ R ((1 - (r : ℂ))⁻¹) + algebraMap ℂ R (1 / ((r : ℂ) - 1)) = 0 := by
    rw [← map_add, ← map_zero (algebraMap ℂ R)]
    congr 1
    rw [show (1 - (r : ℂ)) = -((r : ℂ) - 1) by ring, inv_neg, one_div, neg_add_cancel]
  linear_combination (algebraMap ℂ R (s ^ (-m)) * algebraMap ℂ R ((1 - (r : ℂ))⁻¹)) * h -
    (algebraMap ℂ R (s ^ (-m)) * Gx) * e - G.coeff (2 * m + 2) * h1 -
    ((z : R) * algebraMap ℂ R (s ^ (-m)) * G.coeff (2 * m)) * h2 -
    ((∑ i, roots i) * algebraMap ℂ R (s ^ (-m)) * G.coeff (2 * m)) * h3

/-- Multiplying the input of the center Gaussian, evaluated at Chern classes, by `λ` (the inverse
of the Laurent variable): the coefficient at `m` becomes `λ_j` times the coefficient at `m + 1`
plus `((m + r/2) z + c₁) / (r - 1)` times the coefficient at `m`. -/
@[blueprint "center_gaussian_chern_evaluation.inverse_lambda_mul"]
theorem centerGaussianChernEvaluation_inverseLambdaMul {R : Type*} [CommRing R] [Algebra ℂ R]
    [Algebra ℚ R] [IsScalarTower ℚ ℂ R] (r : ℕ) (hr : 2 ≤ r) (j : Fin (r - 1)) (z : Rˣ)
    (chern : Fin r → R) (f : LaurentSeries R) (m : ℤ) :
    (centerGaussianChernEvaluation r hr j z chern (HahnSeries.single (-1) 1 * f)).coeff m =
      algebraMap ℂ R (lambdaPhase r j) *
        (centerGaussianChernEvaluation r hr j z chern f).coeff (m + 1) +
      (algebraMap ℂ R (((m : ℂ) + (r : ℂ) / 2) / ((r : ℂ) - 1)) * (z : R) +
        algebraMap ℂ R (1 / ((r : ℂ) - 1)) * chern ⟨0, by omega⟩) *
          (centerGaussianChernEvaluation r hr j z chern f).coeff m := by
  let P (t : LaurentSeries R) (n : ℤ) : MvPolynomial.symmetricSubalgebra (Fin r) R :=
    ⟨(iritaniCenterRamifiedGaussianCoefficient r hr j
      (Units.map MvPolynomial.C.toMonoidHom z) MvPolynomial.X
      (t.map MvPolynomial.C)).coeff n, centerGaussianSymmetricCoefficients r hr j z t n⟩
  let Q := (MvPolynomial.aeval chern).comp
    (MvPolynomial.esymmAlgEquiv (Fin r) R (Fintype.card_fin r)).symm.toAlgHom
  let E1 : MvPolynomial.symmetricSubalgebra (Fin r) R :=
    ⟨MvPolynomial.esymm (Fin r) R (((⟨0, by omega⟩ : Fin r) : ℕ) + 1),
      MvPolynomial.esymm_isSymmetric (Fin r) R _⟩
  have hE1 : Q E1 = chern ⟨0, by omega⟩ := by
    change MvPolynomial.aeval chern
      ((MvPolynomial.esymmAlgEquiv (Fin r) R (Fintype.card_fin r)).symm E1) = _
    rw [MvPolynomial.esymmAlgEquiv_symm_apply, MvPolynomial.aeval_X]
  have hE1' : E1.val = ∑ i, MvPolynomial.X i := MvPolynomial.esymm_one (Fin r) R
  let a : R →+* MvPolynomial.symmetricSubalgebra (Fin r) R := algebraMap R _
  have ha : ∀ b, (a b).val = MvPolynomial.C b := fun _ => rfl
  have hQa : ∀ b, Q (a b) = b := fun b => Q.commutes b
  have hp : P (HahnSeries.single (-1) 1 * f) m =
      a (algebraMap ℂ R (lambdaPhase r j)) * P f (m + 1) +
        (a (algebraMap ℂ R (((m : ℂ) + (r : ℂ) / 2) / ((r : ℂ) - 1)) * (z : R)) +
          a (algebraMap ℂ R (1 / ((r : ℂ) - 1))) * E1) * P f m := by
    apply Subtype.ext
    rw [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_add,
      Subalgebra.coe_mul, ha, ha, ha, hE1', map_mul]
    have hm : (HahnSeries.single (-1) 1 * f).map
        (MvPolynomial.C : R →+* MvPolynomial (Fin r) R) =
        HahnSeries.single (-1) 1 * f.map MvPolynomial.C := by
      ext n
      have h1 := HahnSeries.coeff_single_mul_add (r := (1 : R)) (x := f) (a := n + 1) (b := -1)
      have h2 := HahnSeries.coeff_single_mul_add (r := (1 : MvPolynomial (Fin r) R))
        (x := f.map (MvPolynomial.C : R →+* MvPolynomial (Fin r) R)) (a := n + 1) (b := -1)
      rw [show n + 1 + -1 = n by ring] at h1 h2
      rw [HahnSeries.map_coeff, h1, h2, HahnSeries.map_coeff, one_mul, one_mul]
    have h := ramifiedGaussian_inverseLambda_mul r hr j
      (Units.map MvPolynomial.C.toMonoidHom z) (MvPolynomial.X : Fin r → MvPolynomial (Fin r) R)
      (f.map MvPolynomial.C) m
    rw [← hm] at h
    exact h
  have h := congrArg Q hp
  simp only [map_add, map_mul, hQa, hE1] at h
  rw [centerGaussianChernEvaluation_coeff, centerGaussianChernEvaluation_coeff,
    centerGaussianChernEvaluation_coeff]
  exact h

end HodgeAtoms
