module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_gaussian_chern_evaluation
public import Mathlib.RingTheory.Binomial
import HodgeAtoms.Nodes.«def».iritani.center_gaussian_chern_evaluation.additive
import HodgeAtoms.Nodes.«def».iritani.center_gaussian_chern_evaluation.inverse_lambda_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_translation.translation_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_translation.unit_shift_extend
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_translation.center_chern_seed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_translation.center_denominator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_translation.gaussian_recursion_form
import Mathlib.Tactic.Ring

public section

namespace HodgeAtoms

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

/-- Let `f'` be `f` with `λ` moved to `λ - z`, and
`((z - λ) ^ r + ∑ cᵢ (z - λ) ^ (r - 1 - i)) h = λ f'`. Then the centre Gaussian of `h`, evaluated at
the Chern classes `cᵢ`, is the centre Gaussian of `f` moved by `r - 1`. -/
@[blueprint "center_gaussian_chern_evaluation_unit_shift"]
theorem centerGaussianChernEvaluation_unitShift {R : Type*} [CommRing R] [Algebra ℂ R]
    [Algebra ℚ R] [IsScalarTower ℚ ℂ R] (r : ℕ) (hr : 2 ≤ r) (j : Fin (r - 1)) (z : Rˣ)
    (ch : Fin r → R) (f f' h : LaurentSeries R)
    (hf' : ∀ m : ℤ, f'.coeff m =
      ∑ᶠ i : ℕ, (Ring.choose (m - 1) i) • ((z : R) ^ i * f.coeff (m - (i : ℤ))))
    (hh : ((HahnSeries.C (z : R) - HahnSeries.single (-1) 1) ^ r + ∑ i : Fin r,
      HahnSeries.C (ch i) * (HahnSeries.C (z : R) - HahnSeries.single (-1) 1) ^ (r - 1 - i.val)) *
        h = HahnSeries.single (-1) 1 * f') (m : ℤ) :
    (centerGaussianChernEvaluation r hr j z ch h).coeff (m + ((r : ℤ) - 1)) =
      (centerGaussianChernEvaluation r hr j z ch f).coeff m := by
  obtain ⟨E, hE, hElin, hEfil⟩ := exists_centerGaussianChernEvaluation_addMonoidHom r hr j z ch
  obtain ⟨τ, hτ, hτlin, hτfil, hτrec, hτ1⟩ :=
    exists_laurentTranslation (z : R) fun a => mul_comm _ _
  obtain ⟨μ, hμlow, hμden, hμ⟩ := exists_centerDenominator_inverse r (z : R) ch
  have hf : f' = τ f := HahnSeries.ext (funext fun k => (hf' k).trans (hτ f k).symm)
  have hτneg (g : LaurentSeries R) : τ (-HahnSeries.single (-1) 1 * g) =
      (HahnSeries.C (z : R) - HahnSeries.single (-1) 1) * τ g := by
    rw [neg_mul, map_neg, hτrec, HahnSeries.C_apply]
    ring
  have hτpow (k : ℕ) : τ ((-HahnSeries.single (-1) 1) ^ k) =
      (HahnSeries.C (z : R) - HahnSeries.single (-1) 1) ^ k := by
    induction k with
    | zero => rw [pow_zero, pow_zero, hτ1]
    | succ k ih => rw [pow_succ', pow_succ', hτneg, ih]
  let f₀ : LaurentSeries R := (-HahnSeries.single (-1) 1) ^ r + ∑ i : Fin r,
    HahnSeries.C (ch i) * (-HahnSeries.single (-1) 1) ^ (r - 1 - i.val)
  have hτf₀ : τ f₀ = (HahnSeries.C (z : R) - HahnSeries.single (-1) 1) ^ r + ∑ i : Fin r,
      HahnSeries.C (ch i) * (HahnSeries.C (z : R) - HahnSeries.single (-1) 1) ^ (r - 1 - i.val) := by
    rw [map_add, map_sum, hτpow]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [HahnSeries.C_apply, hτlin, hτpow]
  obtain ⟨P, hP0, hP⟩ := centerDenominator_leading r 0 ch
  have hf₀ : f₀ = HahnSeries.single (-(r : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ R P := by
    rw [← hP]
    simp only [map_zero, zero_sub, f₀]
  have hcoeff (k : ℤ) : f₀.coeff k = if k + r < 0 then 0 else
      PowerSeries.coeff (k + r).natAbs P := by
    rw [hf₀, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]
    exact PowerSeries.coeff_coe (R := R) P (k + r)
  have hlam : lambdaPhase r j ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨hα, hβ⟩ := centerGaussian_recursion_form (R := R) r hr (z : R) (ch ⟨0, by omega⟩)
  have key := laurentMap_unitShift_of_one
    (Units.map (algebraMap ℂ R).toMonoidHom (Units.mk0 _ hlam)) _ _ (z : R) ((r : ℤ) - 1) hα E τ μ
    hElin hEfil (fun g k => by
      rw [hE, hE, centerGaussianChernEvaluation_inverseLambdaMul r hr j z ch g k, hβ]
      rfl) hτlin hτfil hτrec hμlow f₀ (-(r : ℤ))
    (fun k hk => by rw [hcoeff, ite_eq_left (by omega)])
    (by
      rw [hcoeff, ite_eq_right (by omega), neg_add_cancel, Int.natAbs_zero,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hP0]
      exact isUnit_one.neg.pow r)
    (fun k => by
      rw [hτf₀, hμden, hE, hE]
      exact centerGaussianChernEvaluation_seed r hr j z ch k) f m
  rw [hμ f' h hh, hf, ← hE, ← hE]
  exact key

end HodgeAtoms
