module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.iritani_center_ramified_gaussian_coefficient
import HodgeAtoms.Nodes.«def».iritani.iritani_center_ramified_gaussian_coefficient.additive
import HodgeAtoms.Nodes.«def».iritani.center_gaussian_chern_evaluation.inverse_lambda_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_translation.translation_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_translation.unit_shift_extend
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_translation.center_root_seed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_translation.gaussian_recursion_form
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring

public section

namespace HodgeAtoms

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

/-- An additive map `τ` of Laurent series in `1 / λ` which fixes `1`, is linear over the
coefficients and sends `λ f` to `(λ - z) τ f` sends `∏ (ρ_i - λ)` to `∏ (ρ_i + z - λ)`. -/
private theorem translation_prod {R ι : Type*} [CommRing R] (z : R) (roots : ι → R)
    (τ : LaurentSeries R →+ LaurentSeries R)
    (hτ : ∀ (a : R) f, τ (HahnSeries.single 0 a * f) = HahnSeries.single 0 a * τ f)
    (hτrec : ∀ f, τ (HahnSeries.single (-1) 1 * f) =
      HahnSeries.single (-1) 1 * τ f - HahnSeries.single 0 z * τ f)
    (hτ1 : τ 1 = 1) (s : Finset ι) :
    τ (∏ i ∈ s, (HahnSeries.C (roots i) - HahnSeries.single (-1) 1)) =
      ∏ i ∈ s, (HahnSeries.C (roots i + z) - HahnSeries.single (-1) 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, hτ1]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, sub_mul, map_sub, hτrec, HahnSeries.C_apply,
      hτ, ih, map_add, HahnSeries.C_apply, HahnSeries.C_apply]
    ring

/-- The ramified centre Gaussian of `λ` is the ramified centre Gaussian of `∏ (ρ_i - λ)`, moved by
`r - 1`. -/
@[blueprint "ramified_gaussian_prod_shift"]
theorem ramifiedGaussian_prod_shift {R : Type*} [CommRing R] [Algebra ℂ R] [Algebra ℚ R]
    [IsScalarTower ℚ ℂ R] (r : ℕ) (hr : 2 ≤ r) (j : Fin (r - 1)) (z : Rˣ) (roots : Fin r → R)
    (m : ℤ) :
    (iritaniCenterRamifiedGaussianCoefficient r hr j z roots
        (HahnSeries.single (-1) 1)).coeff (m + ((r : ℤ) - 1)) =
      (iritaniCenterRamifiedGaussianCoefficient r hr j z roots
        (∏ i, (HahnSeries.C (roots i) - HahnSeries.single (-1) 1))).coeff m := by
  obtain ⟨E, hE, hElin, hEfil⟩ := exists_ramifiedGaussian_addMonoidHom r hr j z roots
  obtain ⟨τ, -, hτlin, hτfil, hτrec, hτ1⟩ := exists_laurentTranslation (z : R) fun a => mul_comm _ _
  let P : PowerSeries R := ∏ i, (1 - PowerSeries.C (roots i + (z : R)) * PowerSeries.X)
  have hP : IsUnit P := PowerSeries.isUnit_iff_constantCoeff.mpr (by
    have h : PowerSeries.constantCoeff P = 1 := by simp [P, map_prod]
    rw [h]
    exact isUnit_one)
  obtain ⟨Q, hQ⟩ := hP.exists_right_inv
  have hPL : HahnSeries.ofPowerSeries ℤ R P =
      ∏ i, (1 - HahnSeries.C (roots i + (z : R)) * HahnSeries.single 1 1) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_sub, map_one, map_mul, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X]
  let μ : LaurentSeries R := HahnSeries.single ((r : ℤ) - 1) ((-1) ^ r) *
    HahnSeries.ofPowerSeries ℤ R Q
  have hμ : (∏ i, (1 - HahnSeries.C (roots i + (z : R)) * HahnSeries.single 1 1)) * μ =
      HahnSeries.single ((r : ℤ) - 1) ((-1) ^ r) := by
    rw [← hPL, mul_left_comm, ← map_mul, hQ, map_one, mul_one]
  have hμlow : ∀ k < (r : ℤ) - 1, μ.coeff k = 0 := by
    intro k hk
    rw [HahnSeries.coeff_single_mul]
    refine (congrArg ((-1) ^ r * ·)
      (PowerSeries.coeff_coe (R := R) Q (k - ((r : ℤ) - 1)))).trans ?_
    rw [ite_eq_left (by omega), mul_zero]
  have hlam : lambdaPhase r j ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨hα, hβ⟩ := centerGaussian_recursion_form (R := R) r hr (z : R) (∑ i, roots i)
  have key := laurentMap_unitShift_of_one
    (Units.map (algebraMap ℂ R).toMonoidHom (Units.mk0 _ hlam)) _ _ (z : R) ((r : ℤ) - 1) hα E τ μ
    hElin hEfil (fun f k => by
      rw [hE, hE, ramifiedGaussian_inverseLambda_mul r hr j z roots f k, hβ]
      rfl) hτlin hτfil hτrec hμlow 1 0
    (fun k hk => by rw [HahnSeries.coeff_one, ite_eq_right hk.ne])
    (by rw [HahnSeries.coeff_one, ite_eq_left rfl]; exact isUnit_one)
    (fun k => by
      rw [hτ1, mul_one, hE, hE]
      exact ramifiedGaussian_unitShift_one r hr j z roots μ hμ k)
    (∏ i, (HahnSeries.C (roots i) - HahnSeries.single (-1) 1)) m
  rw [hE, hE, translation_prod (z : R) roots τ hτlin hτrec hτ1] at key
  have hfac (a : R) : (HahnSeries.C a - HahnSeries.single (-1) 1 : LaurentSeries R) =
      HahnSeries.single (-1) (-1) * (1 - HahnSeries.C a * HahnSeries.single 1 1) := by
    have h₁ : (HahnSeries.single (-1) (-1) : LaurentSeries R) = -HahnSeries.single (-1) 1 :=
      map_neg (HahnSeries.single.addMonoidHom (-1)) 1
    have h₂ : (HahnSeries.single (-1) 1 : LaurentSeries R) * HahnSeries.single 1 1 = 1 := by
      rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]
      rfl
    rw [h₁]
    linear_combination (-HahnSeries.C a) * h₂
  have hprod : μ * ∏ i, (HahnSeries.C (roots i + (z : R)) - HahnSeries.single (-1) 1) =
      HahnSeries.single (-1) 1 := by
    rw [Finset.prod_congr rfl fun i _ => hfac (roots i + (z : R)), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_left_comm, mul_comm μ, hμ,
      HahnSeries.single_pow, HahnSeries.single_mul_single, ← mul_pow, nsmul_eq_mul]
    congr 1
    · ring
    · simp
  rw [hprod] at key
  exact key

end HodgeAtoms
