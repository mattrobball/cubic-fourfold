module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Binomial
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.translate_series

public section

namespace HodgeAtoms

/-- Moving `λ` to `λ - z`, for a central `z`, is an additive map of the Laurent series in
`1 / λ`. It is linear over the coefficients, does not lower orders, fixes `1` and turns
multiplication by `λ` into multiplication by `λ - z`. -/
@[blueprint "exists_laurent_translation"]
theorem exists_laurentTranslation {A : Type*} [Ring A] (z : A) (hz : ∀ a : A, z * a = a * z) :
    ∃ τ : LaurentSeries A →+ LaurentSeries A,
      (∀ f (m : ℤ), (τ f).coeff m =
        ∑ᶠ i : ℕ, (Ring.choose (m - 1) i) • (z ^ i * f.coeff (m - (i : ℤ)))) ∧
      (∀ (a : A) f, τ (HahnSeries.single 0 a * f) = HahnSeries.single 0 a * τ f) ∧
      (∀ f n, (∀ k < n, f.coeff k = 0) → ∀ k < n, (τ f).coeff k = 0) ∧
      (∀ f, τ (HahnSeries.single (-1) 1 * f) =
        HahnSeries.single (-1) 1 * τ f - HahnSeries.single 0 z * τ f) ∧
      τ 1 = 1 := by
  choose t ht using fun f : LaurentSeries A => laurent_inverse_translate_exists z f
  refine ⟨AddMonoidHom.mk' t fun f g => HahnSeries.ext (funext fun m =>
    laurent_inverse_translate_add z f g (t f) (t g) (t (f + g)) (ht f) (ht g) (ht (f + g)) m),
    ht, fun a f => ?_, fun f n h k hk => ?_, fun f => ?_, ?_⟩
  · refine HahnSeries.ext (funext fun m => ?_)
    refine (laurent_inverse_translate_mul z a hz f (HahnSeries.single 0 a * f) (t f)
      (t (HahnSeries.single 0 a * f)) (ht f) (ht _) (fun n => ?_) m).trans ?_
    · rw [HahnSeries.coeff_single_mul, sub_zero]
    · rw [HahnSeries.coeff_single_mul, sub_zero]
      rfl
  · refine (ht f k).trans (finsum_eq_zero_of_forall_eq_zero fun i => ?_)
    rw [h _ (by omega), mul_zero, smul_zero]
  · refine HahnSeries.ext (funext fun m => ?_)
    refine (laurent_inverse_translate_shift z f (HahnSeries.single (-1) 1 * f) (t f)
      (t (HahnSeries.single (-1) 1 * f)) (ht f) (ht _) (fun n => ?_) m).trans ?_
    · rw [HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]
    · rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, one_mul,
        sub_neg_eq_add, sub_zero]
      rfl
  · refine HahnSeries.ext (funext fun m => ?_)
    refine (ht 1 m).trans ?_
    rw [finsum_eq_single _ m.toNat fun i hi => by
      rw [HahnSeries.coeff_one, ite_eq_right (by omega), mul_zero, smul_zero]]
    rcases lt_trichotomy m 0 with h | rfl | h
    · rw [HahnSeries.coeff_one, HahnSeries.coeff_one, ite_eq_right (by omega),
        ite_eq_right (by omega), mul_zero, smul_zero]
    · simp [HahnSeries.coeff_one]
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 1 := ⟨(m - 1).toNat, by omega⟩
      rw [show ((n : ℤ) + 1 - 1) = (n : ℤ) by ring, show ((n : ℤ) + 1).toNat = n + 1 by omega,
        Ring.choose_natCast, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero, zero_smul,
        HahnSeries.coeff_one, ite_eq_right (by omega)]

end HodgeAtoms
