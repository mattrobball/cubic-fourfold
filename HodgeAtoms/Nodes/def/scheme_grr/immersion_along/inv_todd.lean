module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.PowerSeries.CharacteristicSeries
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring

public section

namespace HodgeAtoms.SchemeGRR

open PowerSeries

/-- The coefficient of `X^p` in the product over `j` of `1 - exp (-x_j X)`,
for roots `x_j` in a `ℚ`-algebra `A`, is zero for `p < r`, and for `r ≤ p` it
is the product of the roots times the multiplicative sequence of the inverse
Todd series evaluated at the elementary symmetric polynomials of the roots. -/
@[blueprint "HodgeAtoms.SchemeGRR.invToddRootProduct"]
theorem invToddRootProduct (A : Type*) [CommRing A] [Algebra ℚ A] {r : ℕ}
    (x : Fin r → A) (p : ℕ) :
    coeff p (∏ j, (1 - rescale (-x j) (exp A))) =
      if r ≤ p then (∏ j, x j) *
        MvPolynomial.aeval
          (fun j : Fin r => (Multiset.map x Finset.univ.val).esymm (j.val + 1))
          ((bernoulli'PowerSeries ℚ)⁻¹.multiplicativeSequence r (p - r)) else 0 := by
  have hconst : constantCoeff (bernoulli'PowerSeries ℚ) ≠ 0 := by simp
  have hinv : (bernoulli'PowerSeries ℚ)⁻¹ * bernoulli'PowerSeries ℚ = 1 :=
    PowerSeries.inv_mul_cancel _ hconst
  have hTodd : bernoulli'PowerSeries ℚ * (1 - rescale (-1 : ℚ) (exp ℚ)) = X :=
    TauCeti.bernoulli'PowerSeries_mul_one_sub_exp_neg ℚ
  have hQX : (bernoulli'PowerSeries ℚ)⁻¹ * X = 1 - rescale (-1 : ℚ) (exp ℚ) := by
    calc (bernoulli'PowerSeries ℚ)⁻¹ * X
        = (bernoulli'PowerSeries ℚ)⁻¹ *
            (bernoulli'PowerSeries ℚ * (1 - rescale (-1 : ℚ) (exp ℚ))) := by
          rw [← hTodd]
      _ = ((bernoulli'PowerSeries ℚ)⁻¹ * bernoulli'PowerSeries ℚ) *
            (1 - rescale (-1 : ℚ) (exp ℚ)) := by ring
      _ = 1 - rescale (-1 : ℚ) (exp ℚ) := by rw [hinv, one_mul]
  have hQA : ((bernoulli'PowerSeries ℚ)⁻¹).map (algebraMap ℚ A) * X =
      1 - rescale (-1 : A) (exp A) := by
    have hmap : ((bernoulli'PowerSeries ℚ)⁻¹).map (algebraMap ℚ A) * X =
        ((bernoulli'PowerSeries ℚ)⁻¹ * X).map (algebraMap ℚ A) := by
      simp [map_mul]
    rw [hmap, hQX]
    simp only [map_sub, map_one, ← rescale_map, map_exp, map_neg]
  have hfactor : ∀ j : Fin r, (1 - rescale (-x j) (exp A)) =
      rescale (x j) (((bernoulli'PowerSeries ℚ)⁻¹).map (algebraMap ℚ A)) *
        (C (x j) * X) := by
    intro j
    calc (1 - rescale (-x j) (exp A))
        = rescale (x j) (1 - rescale (-1 : A) (exp A)) := by
          simp only [map_sub, map_one, rescale_rescale, neg_one_mul]
      _ = rescale (x j)
            (((bernoulli'PowerSeries ℚ)⁻¹).map (algebraMap ℚ A) * X) := by
          rw [hQA]
      _ = rescale (x j) (((bernoulli'PowerSeries ℚ)⁻¹).map (algebraMap ℚ A)) *
            rescale (x j) X := map_mul _ _ _
      _ = rescale (x j) (((bernoulli'PowerSeries ℚ)⁻¹).map (algebraMap ℚ A)) *
            (C (x j) * X) := by rw [rescale_X]
  have hprod : (∏ j, (1 - rescale (-x j) (exp A))) =
      X ^ r * (C (∏ j, x j) *
        ∏ j, rescale (x j) (((bernoulli'PowerSeries ℚ)⁻¹).map (algebraMap ℚ A))) := by
    calc (∏ j, (1 - rescale (-x j) (exp A)))
        = ∏ j, (rescale (x j) (((bernoulli'PowerSeries ℚ)⁻¹).map (algebraMap ℚ A)) *
            (C (x j) * X)) :=
          Finset.prod_congr rfl fun j _ => hfactor j
      _ = (∏ j, rescale (x j) (((bernoulli'PowerSeries ℚ)⁻¹).map (algebraMap ℚ A))) *
            (∏ j, (C (x j) * X)) := Finset.prod_mul_distrib
      _ = (∏ j, rescale (x j) (((bernoulli'PowerSeries ℚ)⁻¹).map (algebraMap ℚ A))) *
            (C (∏ j, x j) * X ^ r) := by
          simp [Finset.prod_mul_distrib, ← map_prod]
      _ = X ^ r * (C (∏ j, x j) *
            ∏ j, rescale (x j) (((bernoulli'PowerSeries ℚ)⁻¹).map (algebraMap ℚ A))) := by
          ring
  have hs : (Multiset.map x Finset.univ.val).card = r := by simp
  have haeval := PowerSeries.aeval_multiset_esymm_multiplicativeSequence
    ((bernoulli'PowerSeries ℚ)⁻¹) r (p - r) (Multiset.map x Finset.univ.val) hs
  have hS : ((Multiset.map x Finset.univ.val).map
        fun y => rescale y (((bernoulli'PowerSeries ℚ)⁻¹).map (algebraMap ℚ A))).prod =
      ∏ j, rescale (x j) (((bernoulli'PowerSeries ℚ)⁻¹).map (algebraMap ℚ A)) := by
    simp only [Multiset.map_map, Function.comp_def, Finset.prod_eq_multiset_prod]
  rw [hS] at haeval
  rw [hprod, coeff_X_pow_mul']
  split_ifs with hr
  · rw [coeff_C_mul, ← haeval]
  · rfl

end HodgeAtoms.SchemeGRR
