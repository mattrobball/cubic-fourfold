module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.transform_twist
import HodgeAtoms.Nodes.«def».iritani.divisor_transform.scalar_series.api
import Mathlib.Tactic

public section
open HahnSeries
namespace HodgeAtoms

/-- The matrix of the divisor transform is natural in the coefficient ring. -/
theorem divisorTransformCoeff_map {R H : Type*} [Ring R] [Ring H]
    (ι : LaurentPolynomial R →+* LaurentPolynomial H)
    (hz : ι (LaurentPolynomial.T 1) = LaurentPolynomial.T 1)
    (e : LaurentPolynomial R) (j i : ℤ) :
    ι (divisorTransformCoeff e j i) = divisorTransformCoeff (ι e) j i := by
  have pos (m k : ℕ) : ι (divisorTransformPosCoeff e m k) =
      divisorTransformPosCoeff (ι e) m k := by
    induction m generalizing k with
    | zero => cases k <;> simp
    | succ m ih => cases k <;> simp [ih,hz]
  have neg (n k : ℕ) : ι (divisorTransformNegCoeff e n k) =
      divisorTransformNegCoeff (ι e) n k := by
    induction n generalizing k with
    | zero => cases k <;> simp
    | succ n ih =>
      induction k with
      | zero => simp
      | succ k hk => simp [ih,hk,hz]
  by_cases h : 0 ≤ j
  · simp only [divisorTransformCoeff_of_nonneg h]
    split <;> simp only [neg,map_zero]
  · simp only [divisorTransformCoeff_of_neg h]
    split <;> simp only [pos,map_zero]

/-- Expand the twisted transform in scalar columns acting on the left.
The input coefficients may belong to a noncommutative ring. -/
theorem transform_twist_central {R H : Type*} [CommRing R] [Algebra ℚ R] [Ring H]
    (ι : LaurentPolynomial R →+* LaurentPolynomial H)
    (hz : ι (LaurentPolynomial.T 1) = LaurentPolynomial.T 1)
    (e : LaurentPolynomial R) (g : LaurentSeries (LaurentPolynomial H))
    (lo : ℤ) (hg : ∀ j < lo, g.coeff j = 0) (i : ℤ) :
    (divisorTransform (ι e) ((scalarDelSeries e).map ι * g)).coeff i =
      ∑ j ∈ Finset.Icc lo i, ι ((divisorR e (scalarDelSeries 0 *
        HahnSeries.single j 1)).coeff i) * g.coeff j := by
  classical
  let A := (scalarDelSeries e).map ι
  have ha (j : ℤ) (hj : j < 0) : A.coeff j = 0 := by
    unfold A
    rw [map_coeff,scalarDelSeries_eq,ofPowerSeries_apply,embDomain_notin_image_support,map_zero]
    rintro ⟨n,_,rfl⟩
    change (n : ℤ) < 0 at hj
    omega
  have col (j : ℤ) :
      (divisorTransform (ι e) (A * HahnSeries.single j 1)).coeff i =
      ι ((divisorR e (scalarDelSeries 0 * HahnSeries.single j 1)).coeff i) := by
    rw [← transform_twist]
    have hr (k : ℤ) : (A * HahnSeries.single j 1).coeff k =
        ι ((scalarDelSeries e * HahnSeries.single j 1).coeff k) := by
      rw [coeff_mul_single,coeff_mul_single,mul_one,mul_one,map_coeff]
    have h1 (k : ℤ) (hk : k < j) : (A * HahnSeries.single j 1).coeff k = 0 := by
      rw [coeff_mul_single, ha _ (by omega), zero_mul]
    have h2 (k : ℤ) (hk : k < j) :
        (scalarDelSeries e * HahnSeries.single j 1).coeff k = 0 := by
      rw [coeff_mul_single,scalarDelSeries_eq,ofPowerSeries_apply,
        embDomain_notin_image_support, zero_mul]
      rintro ⟨n,_,hn⟩
      change (n : ℤ) = k - j at hn
      omega
    rw [divisorTransform_coeff_from _ _ h1,divisorTransform_coeff_from _ _ h2,map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul,divisorTransformCoeff_map ι hz,hr]
  let part (s : Finset ℤ) := ∑ j ∈ s, HahnSeries.single j (g.coeff j)
  have eval (s : Finset ℤ) : (divisorTransform (ι e) (A * part s)).coeff i =
      ∑ j ∈ s, ι ((divisorR e (scalarDelSeries 0 * HahnSeries.single j 1)).coeff i) * g.coeff j := by
    induction s using Finset.induction_on with
    | empty =>
      have hzero : divisorTransform (ι e) 0 = 0 := by
        apply HahnSeries.ext
        funext k
        simp [divisorTransform_coeff]
      simp [part,hzero]
    | @insert j s hj ih =>
      have hp : part (insert j s) = single j (g.coeff j) + part s := Finset.sum_insert hj
      have hsingle : single j (g.coeff j) =
          single j (1 : LaurentPolynomial H) * single (0 : ℤ) (g.coeff j) := by
        rw [single_mul_single, add_zero, one_mul]
      rw [hp, mul_add,divisorTransform_add,coeff_add,ih,Finset.sum_insert hj,hsingle,
        ← mul_assoc, divisorTransform_mul_const, coeff_mul_single_zero,col]
  let s := Finset.Icc lo i
  have ht (k : ℤ) (hk : k ≤ i) : (g - part s).coeff k = 0 := by
    rw [coeff_sub,sub_eq_zero]
    unfold part
    rw [coeff_sum]
    by_cases h : lo ≤ k
    · rw [Finset.sum_eq_single_of_mem k (Finset.mem_Icc.mpr ⟨h,hk⟩)]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
    rw [hg k (by omega)]
    symm
    refine Finset.sum_eq_zero fun j hj => ?_
    have hn : k ≠ j := ne_of_lt (lt_of_lt_of_le (by omega : k < lo) (Finset.mem_Icc.mp hj).1)
    simp [hn]
  have tail : ∀ k < i + 1, (A * (g - part s)).coeff k = 0 := by
    intro k hk
    by_contra hn
    obtain ⟨a,h₁,b,h₂,rfl⟩ := HahnSeries.support_mul_subset
      (show k ∈ (A * (g - part s)).support from hn)
    change a + b < i + 1 at hk
    have hna : 0 ≤ a := le_of_not_gt fun h => h₁ (ha a h)
    exact h₂ (ht b (by omega))
  have zero : (divisorTransform (ι e) (A * (g - part s))).coeff i = 0 := by
    rw [divisorTransform_coeff_from _ _ tail]
    simp
  change (divisorTransform (ι e) (A * g)).coeff i = _
  calc
    _ = (divisorTransform (ι e) (A * ((g - part s) + part s))).coeff i := by rw [sub_add_cancel]
    _ = _ := by rw [mul_add,divisorTransform_add,coeff_add,zero,zero_add,eval]

end HodgeAtoms
