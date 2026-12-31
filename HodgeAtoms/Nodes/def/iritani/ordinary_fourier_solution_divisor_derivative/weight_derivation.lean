module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_series
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import Mathlib.Tactic.Ring

public noncomputable section

open scoped Classical

namespace HodgeAtoms

variable {L J I D : Type*} [AddCommGroup L] [LinearOrder J] [LinearOrder I]
    (θ : J → ℤ) (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hA : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (c : J →₀ ℕ) (η : L →+ ℂ)

/-- The derivation of the ring of bulk series that multiplies the coefficient at a Novikov exponent
`l` by `η l`. -/
def bulkWeightDeriv (f : TwistSeries (bulkTwist θ A hA c)) : TwistSeries (bulkTwist θ A hA c) where
  coeff s := η s.1.1 * f.coeff s
  coeff_eq_zero s h := by rw [TwistSeries.coeff_eq_zero _ s h, mul_zero]

theorem bulkWeightDeriv_coeff (f : TwistSeries (bulkTwist θ A hA c)) (s : (L × ℕ) × (J →₀ ℕ)) :
    (bulkWeightDeriv θ A hA c η f).coeff s = η s.1.1 * f.coeff s := by rfl

/-- The product rule for the weight derivation. -/
theorem bulkWeightDeriv_mul (f g : TwistSeries (bulkTwist θ A hA c)) :
    bulkWeightDeriv θ A hA c η (f * g) =
      bulkWeightDeriv θ A hA c η f * g + f * bulkWeightDeriv θ A hA c η g := by
  refine TwistSeries.ext_of_mem fun s hK hg => ?_
  rw [bulkWeightDeriv_coeff, TwistSeries.coeff_add, TwistSeries.coeff_mul _ _ ⟨hK, hg⟩,
    TwistSeries.coeff_mul _ _ ⟨hK, hg⟩, TwistSeries.coeff_mul _ _ ⟨hK, hg⟩, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h1 : s.1.1 = p.1.1.1 + p.2.1.1 :=
    congrArg (fun q => q.1.1) (((bulkTwist θ A hA c).mem_anti s p).mp hp).2.2.symm
  rw [bulkWeightDeriv_coeff, bulkWeightDeriv_coeff, h1, map_add]
  ring

/-- The weight derivation on a lifted family. -/
theorem bulkWeightDeriv_lift (n : ℕ) (F : L × (J →₀ ℕ) → ℂ) :
    bulkWeightDeriv θ A hA c η (bulkLift θ A hA c n F) =
      bulkLift θ A hA c n fun s => η s.1 * F s := by
  refine TwistSeries.ext_of_mem fun s _ _ => ?_
  rw [bulkWeightDeriv_coeff, bulkLift_coeff, bulkLift_coeff, mul_ite, mul_zero]

/-- The weight derivation on the monomial of a curve class. -/
theorem bulkWeightDeriv_class [Zero D] (e : D → L) (χ : D → ℂ) (d : D) :
    bulkWeightDeriv θ A hA c η (bulkClass θ A hA c e χ d) = η (e d) • bulkClass θ A hA c e χ d := by
  refine TwistSeries.ext_of_mem fun s _ _ => ?_
  rw [bulkWeightDeriv_coeff, TwistSeries.coeff_smul]
  by_cases h : (bulkClass θ A hA c e χ d).coeff s = 0
  · rw [h, mul_zero, mul_zero]
  · rw [bulkClass_coeff_ne_zero θ A hA c e χ d s h]

/-- The weight derivation on a monomial of letters is the derivative of the monomial in the direction
of the derivatives of the letters. -/
theorem bulkWeightDeriv_superMonomial (ϑ : I → ℤ) (x : I → TwistSeries (bulkTwist θ A hA c))
    (P : I →₀ ℕ) :
    bulkWeightDeriv θ A hA c η (superMonomial x P) =
      superMonomialDeriv ϑ x 0 (fun i => bulkWeightDeriv θ A hA c η (x i)) P := by
  rw [superMonomial_def, superMonomialDeriv_def]
  induction P.toMultiset.sort (· ≤ ·) with
  | nil =>
    rw [List.map_nil, List.prod_nil, superWordDeriv_nil]
    refine TwistSeries.ext_of_mem fun s _ _ => ?_
    rw [bulkWeightDeriv_coeff, TwistSeries.coeff_one, TwistSeries.coeff_zero]
    split_ifs with h
    · rw [h, show ((0 : (L × ℕ) × (J →₀ ℕ)).1.1) = 0 from rfl, map_zero, zero_mul]
    · rw [mul_zero]
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, bulkWeightDeriv_mul, superWordDeriv_cons, ih,
      if_neg fun h => absurd h.1 (by decide), one_smul]

variable [Zero D] (e : D → L) (χ : D → ℂ) (x : I → L × (J →₀ ℕ) → ℂ)

local notation "ℓ" => bulkLift θ A hA c 0
local notation "𝒳" => bulkClassMonomial θ A hA c e χ x

/-- The weight derivation of a family times a class monomial: the derivative of the family, the
weight of the curve class, and the derivatives of the letters, each moved to the front of the
monomial. -/
theorem bulkWeightDeriv_grouped_coeff [Fintype I] (ϑ : I → ℤ)
    (hpar : ∀ i s, x i s ≠ 0 → (Odd (bulkOddExp θ s.2) ↔ Odd (ϑ i)))
    (w : TwistSeries (bulkTwist θ A hA c)) (d : D) (P : I →₀ ℕ) (s : (L × ℕ) × (J →₀ ℕ)) :
    η s.1.1 * (w * 𝒳 (d, P)).coeff s =
      (bulkWeightDeriv θ A hA c η w * 𝒳 (d, P)).coeff s + η (e d) * (w * 𝒳 (d, P)).coeff s +
        if ∀ i, Odd (ϑ i) → P i ≤ 1 then ∑ j, superDerivCoeff ϑ P j *
          (w * ℓ (fun s => η s.1 * x j s) * 𝒳 (d, P - Finsupp.single j 1)).coeff s else 0 := by
  have hlift : ∀ i s, (ℓ (x i)).coeff s ≠ 0 → (Odd (bulkOddExp θ s.2) ↔ Odd (ϑ i)) := by
    intro i s hs
    refine hpar i (s.1.1, s.2) fun h0 => hs ?_
    rw [bulkLift_coeff, h0, ite_self]
  have hlift' : ∀ i s, (ℓ (fun s => η s.1 * x i s)).coeff s ≠ 0 →
      (Odd (bulkOddExp θ s.2) ↔ Odd (ϑ i)) := by
    intro i s hs
    refine hpar i (s.1.1, s.2) fun h0 => hs ?_
    rw [bulkLift_coeff, h0, mul_zero, ite_self]
  have hcomm := bulkLift_letters_comm θ A hA c ϑ x hpar
  by_cases hP : ∀ i, Odd (ϑ i) → P i ≤ 1
  swap
  · have h0 : 𝒳 (d, P) = 0 := by
      push Not at hP
      obtain ⟨i, hi, hlt⟩ := hP
      rw [bulkClassMonomial_def, superMonomial_eq_zero ϑ _ hcomm P i hi hlt, mul_zero]
    rw [if_neg hP, h0, mul_zero, mul_zero, TwistSeries.coeff_zero, mul_zero, mul_zero, add_zero,
      add_zero]
  have hD : bulkWeightDeriv θ A hA c η (𝒳 (d, P)) = η (e d) • 𝒳 (d, P) +
      ∑ j, superDerivCoeff ϑ P j •
        (ℓ (fun s => η s.1 * x j s) * 𝒳 (d, P - Finsupp.single j 1)) := by
    rw [bulkClassMonomial_def, bulkWeightDeriv_mul, bulkWeightDeriv_class, smul_mul_assoc,
      bulkWeightDeriv_superMonomial θ A hA c η ϑ, superMonomialDeriv_eq ϑ _ hcomm 0 _ ?_ P hP,
      Finset.mul_sum]
    · refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
      rw [mul_smul_comm, ← mul_assoc, ← bulkClass_mul_comm, bulkWeightDeriv_lift, mul_assoc,
        bulkClassMonomial_def]
    · intro i j
      rw [bulkWeightDeriv_lift, zero_add]
      exact bulkSeries_mul_comm θ A hA c _ _ (ϑ i) (ϑ j) (hlift i) (hlift' j)
  have hsum : (w * ∑ j, superDerivCoeff ϑ P j •
      (ℓ (fun s => η s.1 * x j s) * 𝒳 (d, P - Finsupp.single j 1))).coeff s =
      ∑ j, superDerivCoeff ϑ P j *
        (w * ℓ (fun s => η s.1 * x j s) * 𝒳 (d, P - Finsupp.single j 1)).coeff s := by
    rw [Finset.mul_sum, ← TwistSeries.coeffHom_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TwistSeries.coeffHom_apply, mul_smul_comm, TwistSeries.coeff_smul, mul_assoc]
  rw [if_pos hP, ← hsum, ← bulkWeightDeriv_coeff, bulkWeightDeriv_mul, hD, mul_add, mul_smul_comm,
    TwistSeries.coeff_add, TwistSeries.coeff_add, TwistSeries.coeff_smul, add_assoc]

end HodgeAtoms
