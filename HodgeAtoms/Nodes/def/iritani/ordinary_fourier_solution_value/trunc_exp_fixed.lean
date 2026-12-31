module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Algebra.MonoidAlgebra.MapDomain

public noncomputable section

open scoped BigOperators Classical

namespace HodgeAtoms

/-- Uniqueness of truncated-exponential Birkhoff factorization under a `ℂ`-algebra endomorphism
of a (not necessarily commutative) `ℂ`-algebra `H`: if `s = AddMonoidAlgebra.mapRingHom ℤ σ.toRingHom`
fixes `PowerSeries.coeff k (E * V)` for all `k : ℕ`, with `τ 0 = 0`, `v 0 = 1`, and `V` having no
negative powers of `T`, then `σ` fixes every `τ k` and `s` fixes every `Polynomial.toLaurent (v k)`. -/
theorem truncExp_mul_fixed_of_map {H : Type*} [Ring H] [Algebra ℂ H]
    (σ : H →ₐ[ℂ] H) (τ : ℕ → H) (hτ0 : τ 0 = 0)
    (v : ℕ → Polynomial H) (hv0 : v 0 = 1) :
    let A := LaurentPolynomial H
    let s : A →+* A := AddMonoidAlgebra.mapRingHom ℤ σ.toRingHom
    let T : PowerSeries A := PowerSeries.mk fun k =>
      LaurentPolynomial.C (τ k) * LaurentPolynomial.T (-1)
    let E : PowerSeries A := PowerSeries.mk fun k =>
      ∑ a ∈ Finset.range (k + 1), (a.factorial : ℂ)⁻¹ • PowerSeries.coeff k (T ^ a)
    let V : PowerSeries A := PowerSeries.mk fun k => Polynomial.toLaurent (v k)
    (∀ k : ℕ, s (PowerSeries.coeff k (E * V)) = PowerSeries.coeff k (E * V)) →
    ∀ k : ℕ, σ (τ k) = τ k ∧ s (Polynomial.toLaurent (v k)) = Polynomial.toLaurent (v k) := by
  intro A s T E V hfix
  have hs_smul : ∀ (c : ℂ) (x : A), s (c • x) = c • s x := by
    intro c x
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    congr 1
    change AddMonoidAlgebra.mapRingHom ℤ σ.toRingHom
      (LaurentPolynomial.C (algebraMap ℂ H c)) = LaurentPolynomial.C (algebraMap ℂ H c)
    rw [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.mapRingHom_single,
      LaurentPolynomial.single_eq_C]
    exact congrArg LaurentPolynomial.C (σ.commutes c)
  have hT0 : PowerSeries.coeff 0 T = 0 := by
    simp [T, hτ0]
  have hE0 : PowerSeries.coeff 0 E = 1 := by
    simp [E]
  have hV0 : PowerSeries.coeff 0 V = 1 := by
    simp [V, hv0]
  have hs_T : ∀ m : ℕ, s (PowerSeries.coeff m T) =
      LaurentPolynomial.C (σ (τ m)) * LaurentPolynomial.T (-1) := by
    intro m
    simp only [T, PowerSeries.coeff_mk]
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.mapRingHom_single,
      LaurentPolynomial.single_eq_C_mul_T]
    rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k'
    · refine ⟨?_, ?_⟩
      · rw [hτ0, map_zero]
      · rw [hv0, map_one, map_one]
    · set k := k' + 1
      have hT_lt : ∀ m < k, s (PowerSeries.coeff m T) = PowerSeries.coeff m T := by
        intro m hm
        rw [hs_T m, (ih m hm).1]
        simp [T]
      have hV_lt : ∀ m < k, s (PowerSeries.coeff m V) = PowerSeries.coeff m V := by
        intro m hm
        simpa [V] using (ih m hm).2
      have hpow_lt : ∀ (a : ℕ) (m : ℕ), m < k →
          s (PowerSeries.coeff m (T ^ a)) = PowerSeries.coeff m (T ^ a) := by
        intro a
        induction a with
        | zero =>
          intro m _
          rw [pow_zero, PowerSeries.coeff_one]
          split_ifs <;> simp
        | succ a iha =>
          intro m hm
          rw [pow_succ, PowerSeries.coeff_mul, map_sum]
          refine Finset.sum_congr rfl fun pq hpq => ?_
          have hpq_sum : pq.1 + pq.2 = m := Finset.mem_antidiagonal.mp hpq
          have hp : pq.1 < k := by omega
          have hq : pq.2 < k := by omega
          rw [map_mul, iha pq.1 hp, hT_lt pq.2 hq]
      have hpow_ge2 : ∀ a : ℕ, 2 ≤ a →
          s (PowerSeries.coeff k (T ^ a)) = PowerSeries.coeff k (T ^ a) := by
        intro a ha
        obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' ha
        rw [show b + 2 = (b + 1) + 1 by omega, pow_succ, PowerSeries.coeff_mul, map_sum]
        refine Finset.sum_congr rfl fun pq hpq => ?_
        have hpq_sum : pq.1 + pq.2 = k := Finset.mem_antidiagonal.mp hpq
        by_cases hq0 : pq.2 = 0
        · rw [hq0, hT0, mul_zero, map_zero]
        · by_cases hp0 : pq.1 = 0
          · have h0pow : PowerSeries.coeff 0 (T ^ (b + 1)) = 0 := by
              rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
                ← PowerSeries.coeff_zero_eq_constantCoeff, hT0, zero_pow (Nat.succ_ne_zero b)]
            rw [hp0, h0pow, zero_mul, map_zero]
          · have hp : pq.1 < k := by omega
            have hq : pq.2 < k := by omega
            rw [map_mul, hpow_lt (b + 1) pq.1 hp, hT_lt pq.2 hq]
      have hE_lt : ∀ m < k, s (PowerSeries.coeff m E) = PowerSeries.coeff m E := by
        intro m hm
        simp only [E, PowerSeries.coeff_mk, map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hs_smul, hpow_lt a m hm]
      have h1_mem : (1 : ℕ) ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      set R_E : A := ∑ a ∈ (Finset.range (k + 1)).erase 1,
        (a.factorial : ℂ)⁻¹ • PowerSeries.coeff k (T ^ a)
      have hEk : PowerSeries.coeff k E = PowerSeries.coeff k T + R_E := by
        simp only [E, PowerSeries.coeff_mk]
        rw [← Finset.add_sum_erase _ _ h1_mem]
        simp [R_E]
      have hs_RE : s R_E = R_E := by
        simp only [R_E, map_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [hs_smul]
        congr 1
        have ha1 : a ≠ 1 := (Finset.mem_erase.mp ha).1
        rcases eq_or_ne a 0 with rfl | ha0
        · rw [pow_zero, PowerSeries.coeff_one, ite_eq_right (fun h => Nat.succ_ne_zero k' h), map_zero]
        · exact hpow_ge2 a (by omega)
      have h0k_mem : ((0 : ℕ), k) ∈ Finset.antidiagonal k := Finset.mem_antidiagonal.mpr (zero_add k)
      have hk0_mem : (k, (0 : ℕ)) ∈ (Finset.antidiagonal k).erase (0, k) := by
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_antidiagonal.mpr (add_zero k)⟩
        intro heq
        have : k = 0 := congrArg Prod.fst heq
        omega
      set R_sum : A := ∑ pq ∈ ((Finset.antidiagonal k).erase (0, k)).erase (k, 0),
        PowerSeries.coeff pq.1 E * PowerSeries.coeff pq.2 V
      have hEVk : PowerSeries.coeff k (E * V) =
          PowerSeries.coeff k V + PowerSeries.coeff k T + (R_E + R_sum) := by
        rw [PowerSeries.coeff_mul, ← Finset.add_sum_erase _ _ h0k_mem,
          ← Finset.add_sum_erase _ _ hk0_mem]
        rw [hE0, one_mul, hV0, mul_one, hEk]
        abel
      have hs_Rsum : s R_sum = R_sum := by
        simp only [R_sum, map_sum]
        refine Finset.sum_congr rfl fun pq hpq => ?_
        have hne_k0 : pq ≠ (k, 0) := (Finset.mem_erase.mp hpq).1
        have hpq1 := (Finset.mem_erase.mp hpq).2
        have hne_0k : pq ≠ (0, k) := (Finset.mem_erase.mp hpq1).1
        have hsum : pq.1 + pq.2 = k := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hpq1).2
        have hp_lt : pq.1 < k := by
          by_contra hge
          have hp_eq : pq.1 = k := by omega
          have hq_eq : pq.2 = 0 := by omega
          exact hne_k0 (Prod.ext hp_eq hq_eq)
        have hq_lt : pq.2 < k := by
          by_contra hge
          have hq_eq : pq.2 = k := by omega
          have hp_eq : pq.1 = 0 := by omega
          exact hne_0k (Prod.ext hp_eq hq_eq)
        rw [map_mul, hE_lt pq.1 hp_lt, hV_lt pq.2 hq_lt]
      have hsum_eq : s (PowerSeries.coeff k V) + s (PowerSeries.coeff k T) =
          PowerSeries.coeff k V + PowerSeries.coeff k T := by
        have hfk := hfix k
        rw [hEVk, map_add, map_add, map_add, hs_RE, hs_Rsum] at hfk
        exact add_right_cancel hfk
      have hV_neg1 : (PowerSeries.coeff k V).coeff (-1 : ℤ) = 0 := by
        simp only [V, PowerSeries.coeff_mk]
        induction v k using Polynomial.induction_on' with
        | add p q hp hq =>
          rw [map_add]
          change (Polynomial.toLaurent p).coeff (-1 : ℤ) + (Polynomial.toLaurent q).coeff (-1 : ℤ) = 0
          rw [hp, hq, add_zero]
        | monomial n a =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.toLaurent_C,
            Polynomial.toLaurent_X, LaurentPolynomial.T_pow, mul_one,
            ← LaurentPolynomial.single_eq_C_mul_T]
          exact Finsupp.single_eq_of_ne (by omega : (-1 : ℤ) ≠ (n : ℤ))
      have hT_neg1 : (PowerSeries.coeff k T).coeff (-1 : ℤ) = τ k := by
        simp only [T, PowerSeries.coeff_mk]
        rw [← LaurentPolynomial.single_eq_C_mul_T]
        exact Finsupp.single_eq_same
      have hs_coeff : ∀ (p : A) (z : ℤ), (s p).coeff z = σ (p.coeff z) := fun p z => rfl
      have hτ_eq : σ (τ k) = τ k := by
        have hneg1 := congrArg (fun p : A => p.coeff (-1 : ℤ)) hsum_eq
        change (s (PowerSeries.coeff k V)).coeff (-1 : ℤ) +
            (s (PowerSeries.coeff k T)).coeff (-1 : ℤ) =
          (PowerSeries.coeff k V).coeff (-1 : ℤ) + (PowerSeries.coeff k T).coeff (-1 : ℤ) at hneg1
        rw [hs_coeff, hs_coeff, hV_neg1, hT_neg1, map_zero, zero_add, zero_add] at hneg1
        exact hneg1
      have hTk_fix : s (PowerSeries.coeff k T) = PowerSeries.coeff k T := by
        rw [hs_T k, hτ_eq]
        simp [T]
      have hVk_fix : s (PowerSeries.coeff k V) = PowerSeries.coeff k V := by
        rw [hTk_fix] at hsum_eq
        exact add_right_cancel hsum_eq
      exact ⟨hτ_eq, by simpa [V] using hVk_fix⟩

end HodgeAtoms
