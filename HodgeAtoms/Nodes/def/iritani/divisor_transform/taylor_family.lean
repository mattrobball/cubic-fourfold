module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.taylor_entry.api
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.central
import HodgeAtoms.Nodes.«def».iritani.divisor_transform.scalar_series.api
import Mathlib.Tactic

public section
namespace HodgeAtoms
open HahnSeries
/-- A common Taylor family interpolates between the translated input
and the transformed output, including for noncommutative coefficients. -/
theorem exists_divisorTaylorFamily {R H : Type*} [CommRing R] [Algebra ℚ R] [Ring H]
    (ι : LaurentPolynomial R →+* LaurentPolynomial H)
    (hz : ι (LaurentPolynomial.T 1) = LaurentPolynomial.T 1)
    (e : LaurentPolynomial R) (g : LaurentSeries (LaurentPolynomial H))
    (lo : ℤ) (hg : ∀ j < lo, g.coeff j = 0) :
    ∃ W : ℤ → ℕ → ℕ → LaurentPolynomial H,
      (∀ (r : ℤ) (i m : ℕ), r < lo + i + 2 * (m : ℤ) → W r i m = 0) ∧
      (∀ (r : ℤ) (i : ℕ), W r i 0 =
        ι (ratInvFact i * LaurentPolynomial.T (-(i : ℤ)) * fallingCoeff e r i) *
        ∑ j ∈ Finset.Icc lo (r-i),
          ι ((scalarDelSeries 0).coeff (r-i-j)) * g.coeff j) ∧
      (∀ (r : ℤ) (i m B : ℕ), r ≤ lo + B →
        ((m+1 : ℕ) : LaurentPolynomial H) * LaurentPolynomial.T 1 * W r i (m+1) =
          ∑ k ∈ Finset.range (B+1), if 2 ≤ k then
            (((i+k).choose k : ℕ) : LaurentPolynomial H) * LaurentPolynomial.T k *
              W r (i+k) m else 0) ∧
      ∀ (p : ℤ) (B : ℕ), p ≤ lo + B →
        (divisorTransform (ι e) ((scalarDelSeries e).map ι * g)).coeff p =
          ∑ m ∈ Finset.range (B+1), W (p+m) 0 m := by
  let f (j : ℤ) := scalarDelSeries (0 : LaurentPolynomial R) * HahnSeries.single j 1
  have hf (j : ℤ) (k : ℤ) (hk : k < j) : (f j).coeff k = 0 := by
    unfold f
    rw [coeff_mul_single,scalarDelSeries_eq,ofPowerSeries_apply,
      embDomain_notin_image_support,zero_mul]
    rintro ⟨n,_,hn⟩
    change (n : ℤ) = k - j at hn
    omega
  let W (r : ℤ) (i m : ℕ) := ∑ j ∈ Finset.Icc lo r,
    ι (divisorTaylorEntry e (f j) r i m) * g.coeff j
  have hw (r : ℤ) (i m : ℕ) (a : ℤ) (ha : a ≤ r) (hb : r ≤ a + i + 2 * (m : ℤ)) :
      W r i m = ∑ j ∈ Finset.Icc lo a, ι (divisorTaylorEntry e (f j) r i m) * g.coeff j := by
    symm
    apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl ha)
    intro j hj hn
    rw [Finset.mem_Icc] at hj hn
    rw [divisorTaylorEntry_zero_of_lt e _ j (hf j) _ _ _ (by omega),map_zero,zero_mul]
  refine ⟨W,?_,?_,?_,?_⟩
  · intro r i m hr
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [divisorTaylorEntry_zero_of_lt e _ j (hf j) _ _ _ (by omega),map_zero,zero_mul]
  · intro r i
    rw [hw r i 0 (r-i) (by omega) (by omega),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [divisorTaylorEntry_base,map_mul,mul_assoc]
    unfold f
    rw [coeff_mul_single,mul_one]
  · intro r i m B hb
    have hT (k : ℕ) : ι (LaurentPolynomial.T k) = LaurentPolynomial.T k := by
      have ht : (k : ℤ) = k * (1 : ℤ) := (mul_one _).symm
      rw [ht,← LaurentPolynomial.T_pow,← LaurentPolynomial.T_pow,map_pow,hz]
    unfold W
    simp only [Finset.mul_sum]
    have hterm (k : ℕ) :
        (if 2 ≤ k then ∑ j ∈ Finset.Icc lo r,
          (((i+k).choose k : ℕ) : LaurentPolynomial H) * LaurentPolynomial.T k *
            (ι (divisorTaylorEntry e (f j) r (i+k) m) * g.coeff j) else 0) =
        ∑ j ∈ Finset.Icc lo r, (if 2 ≤ k then
          (((i+k).choose k : ℕ) : LaurentPolynomial H) * LaurentPolynomial.T k *
            (ι (divisorTaylorEntry e (f j) r (i+k) m) * g.coeff j) else 0) := by
      by_cases h : 2 ≤ k <;> simp [h]
    simp_rw [hterm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := (Finset.mem_Icc.mp hj).1
    have h := congrArg ι (divisorTaylorEntry_succ e _ j (hf j) r i m B (by omega))
    rw [map_mul,map_mul,map_natCast,hz,map_sum] at h
    rw [← mul_assoc,h,Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : 2 ≤ k <;> simp [h,hT,mul_assoc]
  · intro p B hb
    rw [transform_twist_central ι hz e g lo hg]
    conv_rhs =>
      arg 2
      ext m
      rw [hw (p+m) 0 m p (by omega) (by omega)]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := (Finset.mem_Icc.mp hj).1
    change ι ((divisorR e (f j)).coeff p) * _ = _
    rw [divisorTaylorEntry_sum e _ j (hf j) p B (by omega),map_sum,Finset.sum_mul]
end HodgeAtoms
