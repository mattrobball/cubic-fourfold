module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».formal_gaussian_stationary_moments
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Algebra.Polynomial.Derivative
import HodgeAtoms.Nodes.«def».formal_gaussian_stationary_moments.api

public section

namespace HodgeAtoms

/-- Change of variable `u ↦ u - z t` for the formal Gaussian moment functional of variance `z`
(the Cameron–Martin shift): applied coefficientwise in `t`, the moment functional of
`e^(u t) G(t, u)` equals `e^(z t² / 2)` times the moment functional of `G(t, u + z t)`, where
`G(t, u + z t)` is expanded by Taylor's formula in `u`. -/
@[blueprint "stationary_gaussian_series_unit.gaussian_shift"]
theorem formalGaussianStationaryMoments_shift {R : Type*} [CommRing R] [Algebra ℚ R] (z : R)
    (G : PowerSeries (Polynomial R)) :
    let M : Polynomial R → R := fun p =>
      ∑ n ∈ Finset.range (p.natDegree / 2 + 1),
        PowerSeries.coeff n (formalGaussianStationaryMoments (p : PowerSeries R)) * z ^ n
    PowerSeries.mk (fun k => M (PowerSeries.coeff k
        (PowerSeries.rescale Polynomial.X (PowerSeries.exp (Polynomial R)) * G))) =
      PowerSeries.subst (PowerSeries.C (algebraMap ℚ R (1 / 2) * z) * PowerSeries.X ^ 2)
          (PowerSeries.exp R) *
        PowerSeries.mk (fun k => M (∑ ij ∈ Finset.antidiagonal k,
          Polynomial.C (z ^ ij.1 * algebraMap ℚ R (1 / (ij.1.factorial : ℚ))) *
            Polynomial.derivative^[ij.1] (PowerSeries.coeff ij.2 G))) := by
  intro M
  have hM_frame : ∀ p : Polynomial R, M p =
      ∑ n ∈ Finset.range (p.natDegree / 2 + 1),
        PowerSeries.coeff n (formalGaussianStationaryMoments (p : PowerSeries R)) * z ^ n :=
    fun p => rfl
  have hM_add : ∀ p q : Polynomial R, M (p + q) = M p + M q :=
    fun p q => formalGaussianStationaryMoments_sum_add z p q
  have hM_C : ∀ (b : R) (p : Polynomial R), M (Polynomial.C b * p) = b * M p :=
    fun b p => formalGaussianStationaryMoments_sum_smul z b p
  have hIBP : ∀ p : Polynomial R, M (Polynomial.X * p) = z * M (Polynomial.derivative p) :=
    fun p => formalGaussianStationaryMoments_sum_X_mul z p
  have hM_zero : M 0 = 0 := by
    rw [hM_frame 0]
    simp [formalGaussianStationaryMoments_coeff]
  have hM_sum : ∀ (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → Polynomial R),
      M (∑ i ∈ s, f i) = ∑ i ∈ s, M (f i) := by
    intro s f
    induction s using Finset.induction with
    | empty => simp [hM_zero]
    | insert a s ha IH =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hM_add, IH]
  have hM_ext : ∀ (p : Polynomial R) (K : ℕ), p.natDegree / 2 + 1 ≤ K →
      M p = ∑ n ∈ Finset.range K,
        p.coeff (2 * n) * (Nat.doubleFactorial (2 * n - 1) : R) * z ^ n := by
    intro p K hK
    rw [hM_frame p, formalGaussianStationaryMoments_sum_eq z p K hK]
  have hMX_even : ∀ m : ℕ, M (Polynomial.X ^ (2 * m)) =
      (Nat.doubleFactorial (2 * m - 1) : R) * z ^ m := by
    intro m
    have hdeg : (Polynomial.X ^ (2 * m) : Polynomial R).natDegree / 2 + 1 ≤ m + 1 := by
      have h := Polynomial.natDegree_X_pow_le (R := R) (n := 2 * m)
      omega
    rw [hM_ext _ (m + 1) hdeg]
    refine (Finset.sum_eq_single m ?_ ?_).trans ?_
    · intro n _ hnm
      have hne : 2 * n ≠ 2 * m := by omega
      simp [Polynomial.coeff_X_pow, hne]
    · intro hm
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm
    · simp
  have hMX_odd : ∀ m : ℕ, M (Polynomial.X ^ (2 * m + 1)) = 0 := by
    intro m
    have hdeg : (Polynomial.X ^ (2 * m + 1) : Polynomial R).natDegree / 2 + 1 ≤ m + 1 := by
      have h := Polynomial.natDegree_X_pow_le (R := R) (n := 2 * m + 1)
      omega
    rw [hM_ext _ (m + 1) hdeg]
    apply Finset.sum_eq_zero
    intro n _
    have hne : 2 * n ≠ 2 * m + 1 := by omega
    simp [Polynomial.coeff_X_pow, hne]
  have hfact_succ : ∀ b : ℕ,
      algebraMap ℚ R (1 / ((b + 1).factorial : ℚ)) * ((b + 1 : ℕ) : R) =
        algebraMap ℚ R (1 / (b.factorial : ℚ)) := by
    intro b
    have h1 : (((b + 1 : ℕ) : R)) = algebraMap ℚ R (((b + 1 : ℕ) : ℚ)) := by simp
    rw [h1, ← map_mul]
    congr 1
    have hb : ((b.factorial : ℚ)) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  have hE_even : ∀ m : ℕ,
      PowerSeries.coeff (2 * m)
          (PowerSeries.subst (PowerSeries.C (algebraMap ℚ R (1 / 2) * z) * PowerSeries.X ^ 2)
            (PowerSeries.exp R)) =
        (algebraMap ℚ R (1 / 2) * z) ^ m * algebraMap ℚ R (1 / (m.factorial : ℚ)) := by
    intro m
    have hcoeff_pow : ∀ (d k : ℕ),
        PowerSeries.coeff k
            ((PowerSeries.C (algebraMap ℚ R (1 / 2) * z) * PowerSeries.X ^ 2) ^ d) =
          if k = 2 * d then (algebraMap ℚ R (1 / 2) * z) ^ d else 0 := by
      intro d k
      rw [mul_pow, ← pow_mul, ← map_pow PowerSeries.C (algebraMap ℚ R (1 / 2) * z) d,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      by_cases h : k = 2 * d <;> simp [h]
    have hb : PowerSeries.HasSubst
        (PowerSeries.C (algebraMap ℚ R (1 / 2) * z) * PowerSeries.X ^ 2 : PowerSeries R) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
    rw [PowerSeries.coeff_subst' hb]
    refine (finsum_eq_single _ m ?_).trans ?_
    · intro d hd
      rw [hcoeff_pow d (2 * m)]
      simp [show ¬ (2 * m = 2 * d) by omega]
    · rw [hcoeff_pow m (2 * m)]
      simp [PowerSeries.coeff_exp, smul_eq_mul, mul_comm]
  have hE_odd : ∀ m : ℕ,
      PowerSeries.coeff (2 * m + 1)
          (PowerSeries.subst (PowerSeries.C (algebraMap ℚ R (1 / 2) * z) * PowerSeries.X ^ 2)
            (PowerSeries.exp R)) = 0 := by
    intro m
    have hcoeff_pow : ∀ (d k : ℕ),
        PowerSeries.coeff k
            ((PowerSeries.C (algebraMap ℚ R (1 / 2) * z) * PowerSeries.X ^ 2) ^ d) =
          if k = 2 * d then (algebraMap ℚ R (1 / 2) * z) ^ d else 0 := by
      intro d k
      rw [mul_pow, ← pow_mul, ← map_pow PowerSeries.C (algebraMap ℚ R (1 / 2) * z) d,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      by_cases h : k = 2 * d <;> simp [h]
    have hb : PowerSeries.HasSubst
        (PowerSeries.C (algebraMap ℚ R (1 / 2) * z) * PowerSeries.X ^ 2 : PowerSeries R) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
    rw [PowerSeries.coeff_subst' hb]
    refine (finsum_eq_single _ 0 ?_).trans ?_
    · intro d _
      rw [hcoeff_pow d (2 * m + 1)]
      simp [show ¬ (2 * m + 1 = 2 * d) by omega]
    · rw [hcoeff_pow 0 (2 * m + 1)]
      simp
  have hA1 : ∀ k : ℕ, algebraMap ℚ R (1 / (k.factorial : ℚ)) * M (Polynomial.X ^ k) =
      PowerSeries.coeff k
        (PowerSeries.subst (PowerSeries.C (algebraMap ℚ R (1 / 2) * z) * PowerSeries.X ^ 2)
          (PowerSeries.exp R)) := by
    intro k
    have hnat : ∀ m : ℕ, ((2 * m).factorial : ℚ) =
        (Nat.doubleFactorial (2 * m - 1) : ℚ) * (2 ^ m * (m.factorial : ℚ)) := by
      intro m
      cases m with
      | zero => simp
      | succ m =>
        have h1 : (2 * (m + 1)).factorial =
            (2 * (m + 1) - 1).doubleFactorial * (2 ^ (m + 1) * (m + 1).factorial) := by
          have f1 := Nat.factorial_eq_mul_doubleFactorial (2 * m + 1)
          have f2 := Nat.doubleFactorial_two_mul (m + 1)
          have e1 : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
          have e2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
          rw [e1] at f1
          calc (2 * (m + 1)).factorial
              = (2 * (m + 1)).doubleFactorial * (2 * m + 1).doubleFactorial := f1
            _ = (2 ^ (m + 1) * (m + 1).factorial) * (2 * m + 1).doubleFactorial := by
                rw [f2]
            _ = (2 * (m + 1) - 1).doubleFactorial * (2 ^ (m + 1) * (m + 1).factorial) := by
                rw [e2]; ring
        exact_mod_cast h1
    have hℚ : ∀ m : ℕ, (1 / ((2 * m).factorial : ℚ)) *
        (Nat.doubleFactorial (2 * m - 1) : ℚ) =
        (1 / 2) ^ m * (1 / (m.factorial : ℚ)) := by
      intro m
      rw [hnat m]
      have h1 : (Nat.doubleFactorial (2 * m - 1) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
      have h2 : ((m.factorial : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have h3 : ((2 : ℚ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
      field_simp
      rw [← mul_pow]
      simp
    rcases Nat.even_or_odd k with hk | hk
    · obtain ⟨m, rfl⟩ := hk
      rw [← two_mul m, hMX_even m, hE_even m]
      have hdfR : ((Nat.doubleFactorial (2 * m - 1) : ℕ) : R) =
          algebraMap ℚ R ((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℚ) := by simp
      rw [hdfR]
      calc algebraMap ℚ R (1 / ((2 * m).factorial : ℚ)) *
            (algebraMap ℚ R ((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℚ) * z ^ m)
          = algebraMap ℚ R ((1 / ((2 * m).factorial : ℚ)) *
              (Nat.doubleFactorial (2 * m - 1) : ℚ)) * z ^ m := by
            rw [map_mul]; ring
        _ = algebraMap ℚ R ((1 / 2) ^ m * (1 / (m.factorial : ℚ))) * z ^ m := by
            rw [hℚ m]
        _ = (algebraMap ℚ R (1 / 2) * z) ^ m * algebraMap ℚ R (1 / (m.factorial : ℚ)) := by
            rw [map_mul, map_pow, mul_pow]; ring
    · obtain ⟨m, rfl⟩ := hk
      rw [hMX_odd m, hE_odd m]
      simp
  have hderiv_iter_C : ∀ (i : ℕ) (a : R),
      Polynomial.derivative^[i] (Polynomial.C a) =
        if i = 0 then Polynomial.C a else 0 := by
    intro i a
    induction i with
    | zero => simp
    | succ i IH =>
      rw [Function.iterate_succ_apply', IH]
      by_cases hi : i = 0
      · subst hi; simp
      · simp [hi]
  have hderiv_iter_add : ∀ (i : ℕ) (p q : Polynomial R),
      Polynomial.derivative^[i] (p + q) =
        Polynomial.derivative^[i] p + Polynomial.derivative^[i] q := by
    intro i p q
    induction i with
    | zero => simp
    | succ i IH => simp only [Function.iterate_succ_apply', IH, Polynomial.derivative_add]
  have hderiv_X_succ : ∀ (j : ℕ) (q : Polynomial R),
      Polynomial.derivative^[j + 1] (Polynomial.X * q) =
        Polynomial.X * Polynomial.derivative^[j + 1] q +
          Polynomial.C (((j + 1 : ℕ) : R)) * Polynomial.derivative^[j] q := by
    intro j q
    induction j with
    | zero =>
      simp [Polynomial.derivative_mul, add_comm]
    | succ j IH =>
      have hstep : Polynomial.derivative^[j + 1 + 1] (Polynomial.X * q) =
          Polynomial.derivative (Polynomial.derivative^[j + 1] (Polynomial.X * q)) :=
        Function.iterate_succ_apply' _ _ _
      rw [hstep, IH, Polynomial.derivative_add, Polynomial.derivative_mul,
        Polynomial.derivative_mul, Polynomial.derivative_X]
      simp only [← Function.iterate_succ_apply', Polynomial.derivative_C, zero_mul]
      have hC : (1 : Polynomial R) + Polynomial.C (((j + 1 : ℕ) : R)) =
          Polynomial.C (((j + 1 + 1 : ℕ) : R)) := by
        rw [← Polynomial.C_1, ← Polynomial.C_add]
        congr 1
        push_cast
        ring
      linear_combination (Polynomial.derivative^[j + 1] q) * hC
  have hI_C : ∀ a : R,
      PowerSeries.mk (fun k => algebraMap ℚ R (1 / (k.factorial : ℚ)) *
          M (Polynomial.X ^ k * Polynomial.C a)) =
        PowerSeries.subst (PowerSeries.C (algebraMap ℚ R (1 / 2) * z) * PowerSeries.X ^ 2)
            (PowerSeries.exp R) *
          PowerSeries.mk (fun i => algebraMap ℚ R (1 / (i.factorial : ℚ)) * z ^ i *
            M (Polynomial.derivative^[i] (Polynomial.C a))) := by
    intro a
    have hM1 : M 1 = 1 := by
      have h := hMX_even 0
      simpa using h
    have hMCa : M (Polynomial.C a) = a := by
      have h := hM_C a 1
      simpa [hM1] using h
    have hBfun : ∀ i : ℕ, algebraMap ℚ R (1 / (i.factorial : ℚ)) * z ^ i *
        M (Polynomial.derivative^[i] (Polynomial.C a)) = if i = 0 then a else 0 := by
      intro i
      rw [hderiv_iter_C]
      by_cases hi : i = 0
      · subst hi; simp [hMCa]
      · simp [hi, hM_zero]
    ext k
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    dsimp only
    refine Eq.trans ?_ (Finset.sum_eq_single k ?_ ?_).symm
    · simp only [Nat.sub_self, hBfun 0, ite_true]
      rw [mul_comm (Polynomial.X ^ k) (Polynomial.C a), hM_C, ← hA1 k]
      ring
    · intro c hc hck
      rw [Finset.mem_range] at hc
      rw [hBfun (k - c)]
      simp [show k - c ≠ 0 by omega]
    · intro hk
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk
  have hA_add : ∀ p q : Polynomial R,
      PowerSeries.mk (fun k => algebraMap ℚ R (1 / (k.factorial : ℚ)) *
          M (Polynomial.X ^ k * (p + q))) =
        PowerSeries.mk (fun k => algebraMap ℚ R (1 / (k.factorial : ℚ)) *
            M (Polynomial.X ^ k * p)) +
          PowerSeries.mk (fun k => algebraMap ℚ R (1 / (k.factorial : ℚ)) *
            M (Polynomial.X ^ k * q)) := by
    intro p q
    ext k
    simp only [PowerSeries.coeff_mk, map_add]
    rw [mul_add, hM_add]
    ring
  have hB_add : ∀ p q : Polynomial R,
      PowerSeries.mk (fun i => algebraMap ℚ R (1 / (i.factorial : ℚ)) * z ^ i *
          M (Polynomial.derivative^[i] (p + q))) =
        PowerSeries.mk (fun i => algebraMap ℚ R (1 / (i.factorial : ℚ)) * z ^ i *
            M (Polynomial.derivative^[i] p)) +
          PowerSeries.mk (fun i => algebraMap ℚ R (1 / (i.factorial : ℚ)) * z ^ i *
            M (Polynomial.derivative^[i] q)) := by
    intro p q
    ext i
    simp only [PowerSeries.coeff_mk, map_add]
    rw [hderiv_iter_add, hM_add]
    ring
  have hA_X : ∀ q : Polynomial R,
      PowerSeries.mk (fun k => algebraMap ℚ R (1 / (k.factorial : ℚ)) *
          M (Polynomial.X ^ k * (Polynomial.X * q))) =
        PowerSeries.C z *
          (PowerSeries.mk (fun k => algebraMap ℚ R (1 / (k.factorial : ℚ)) *
              M (Polynomial.X ^ k * Polynomial.derivative q)) +
            PowerSeries.X *
              PowerSeries.mk (fun k => algebraMap ℚ R (1 / (k.factorial : ℚ)) *
                M (Polynomial.X ^ k * q))) := by
    intro q
    ext k
    cases k with
    | zero => simp [hIBP q]
    | succ b =>
      simp only [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, map_add,
        PowerSeries.coeff_succ_X_mul]
      have hpoly : Polynomial.X ^ (b + 1) * (Polynomial.X * q) =
          Polynomial.X * (Polynomial.X ^ (b + 1) * q) := by ring
      have hderiv : Polynomial.derivative (Polynomial.X ^ (b + 1) * q) =
          Polynomial.C (((b + 1 : ℕ) : R)) * (Polynomial.X ^ b * q) +
            Polynomial.X ^ (b + 1) * Polynomial.derivative q := by
        rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow]
        simp only [Nat.add_sub_cancel]
        ring
      rw [hpoly, hIBP, hderiv, hM_add, hM_C]
      linear_combination (z * M (Polynomial.X ^ b * q)) * hfact_succ b
  have hB_X : ∀ q : Polynomial R,
      PowerSeries.mk (fun i => algebraMap ℚ R (1 / (i.factorial : ℚ)) * z ^ i *
          M (Polynomial.derivative^[i] (Polynomial.X * q))) =
        PowerSeries.C z *
          (PowerSeries.mk (fun i => algebraMap ℚ R (1 / (i.factorial : ℚ)) * z ^ i *
              M (Polynomial.derivative^[i] (Polynomial.derivative q))) +
            PowerSeries.X *
              PowerSeries.mk (fun i => algebraMap ℚ R (1 / (i.factorial : ℚ)) * z ^ i *
                M (Polynomial.derivative^[i] q))) := by
    intro q
    ext i
    cases i with
    | zero => simp [hIBP q]
    | succ j =>
      simp only [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, map_add,
        PowerSeries.coeff_succ_X_mul]
      have hiter : Polynomial.derivative^[j + 1] (Polynomial.derivative q) =
          Polynomial.derivative^[j + 1 + 1] q :=
        (Function.iterate_succ_apply _ _ _).symm
      rw [hderiv_X_succ j q, hM_add, hM_C, hIBP,
        ← Function.iterate_succ_apply' (⇑Polynomial.derivative) (j + 1) q, ← hiter]
      linear_combination (z ^ (j + 1) * M (Polynomial.derivative^[j] q)) * hfact_succ j
  have hI : ∀ (N : ℕ) (p : Polynomial R), p.natDegree ≤ N →
      PowerSeries.mk (fun k => algebraMap ℚ R (1 / (k.factorial : ℚ)) *
          M (Polynomial.X ^ k * p)) =
        PowerSeries.subst (PowerSeries.C (algebraMap ℚ R (1 / 2) * z) * PowerSeries.X ^ 2)
            (PowerSeries.exp R) *
          PowerSeries.mk (fun i => algebraMap ℚ R (1 / (i.factorial : ℚ)) * z ^ i *
            M (Polynomial.derivative^[i] p)) := by
    intro N
    induction N with
    | zero =>
      intro p hp
      rw [Polynomial.eq_C_of_natDegree_le_zero hp]
      exact hI_C _
    | succ N IH =>
      intro p hp
      have hp_eq : p = Polynomial.C (p.coeff 0) + Polynomial.X * Polynomial.divX p := by
        rw [add_comm]
        exact (Polynomial.X_mul_divX_add p).symm
      have hq_deg : (Polynomial.divX p).natDegree ≤ N := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro m hm
        rw [Polynomial.coeff_divX]
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        omega
      have hq'_deg : (Polynomial.derivative (Polynomial.divX p)).natDegree ≤ N :=
        (Polynomial.natDegree_derivative_le _).trans (by omega)
      rw [hp_eq, hA_add, hB_add, mul_add, hA_X, hB_X]
      linear_combination hI_C (p.coeff 0) +
        PowerSeries.C z * IH (Polynomial.derivative (Polynomial.divX p)) hq'_deg +
        (PowerSeries.C z * PowerSeries.X) * IH (Polynomial.divX p) hq_deg
  have hGdecomp : ∀ G' : PowerSeries (Polynomial R),
      G' = PowerSeries.C (PowerSeries.coeff 0 G') +
        PowerSeries.X * (PowerSeries.mk fun j => PowerSeries.coeff (j + 1) G') := by
    intro G'
    ext k
    cases k with
    | zero => simp
    | succ j => simp [PowerSeries.coeff_succ_X_mul]
  have hS_decomp : ∀ G' : PowerSeries (Polynomial R),
      PowerSeries.mk (fun k => M (∑ ij ∈ Finset.antidiagonal k,
          Polynomial.C (z ^ ij.1 * algebraMap ℚ R (1 / (ij.1.factorial : ℚ))) *
            Polynomial.derivative^[ij.1] (PowerSeries.coeff ij.2 G'))) =
        PowerSeries.mk (fun i => algebraMap ℚ R (1 / (i.factorial : ℚ)) * z ^ i *
            M (Polynomial.derivative^[i] (PowerSeries.coeff 0 G'))) +
          PowerSeries.X *
            PowerSeries.mk (fun k => M (∑ ij ∈ Finset.antidiagonal k,
              Polynomial.C (z ^ ij.1 * algebraMap ℚ R (1 / (ij.1.factorial : ℚ))) *
                Polynomial.derivative^[ij.1]
                  (PowerSeries.coeff ij.2
                    (PowerSeries.mk fun j => PowerSeries.coeff (j + 1) G')))) := by
    intro G'
    have hshift : ∀ (H : PowerSeries (Polynomial R)) (k : ℕ),
        M (∑ ij ∈ Finset.antidiagonal k,
            Polynomial.C (z ^ ij.1 * algebraMap ℚ R (1 / (ij.1.factorial : ℚ))) *
              Polynomial.derivative^[ij.1] (PowerSeries.coeff ij.2 H)) =
          ∑ ij ∈ Finset.antidiagonal k,
            z ^ ij.1 * algebraMap ℚ R (1 / (ij.1.factorial : ℚ)) *
              M (Polynomial.derivative^[ij.1] (PowerSeries.coeff ij.2 H)) := by
      intro H k
      rw [hM_sum]
      apply Finset.sum_congr rfl
      intro ij _
      rw [hM_C]
    ext k
    cases k with
    | zero => simp
    | succ m =>
      simp only [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_succ_X_mul]
      have htail : M (∑ ij ∈ Finset.antidiagonal m,
            Polynomial.C (z ^ ij.1 * algebraMap ℚ R (1 / (ij.1.factorial : ℚ))) *
              Polynomial.derivative^[ij.1] (PowerSeries.coeff (ij.2 + 1) G')) =
          ∑ ij ∈ Finset.antidiagonal m,
            z ^ ij.1 * algebraMap ℚ R (1 / (ij.1.factorial : ℚ)) *
              M (Polynomial.derivative^[ij.1] (PowerSeries.coeff (ij.2 + 1) G')) := by
        rw [hM_sum]
        apply Finset.sum_congr rfl
        intro ij _
        rw [hM_C]
      rw [hshift G' (m + 1), htail,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      dsimp only
      rw [Finset.sum_range_succ]
      have hterm : ∀ i ∈ Finset.range (m + 1),
          z ^ i * algebraMap ℚ R (1 / (i.factorial : ℚ)) *
              M (Polynomial.derivative^[i] (PowerSeries.coeff (m + 1 - i) G')) =
            z ^ i * algebraMap ℚ R (1 / (i.factorial : ℚ)) *
              M (Polynomial.derivative^[i] (PowerSeries.coeff ((m - i) + 1) G')) := by
        intro i hi
        rw [Finset.mem_range] at hi
        rw [show m + 1 - i = (m - i) + 1 by omega]
      have hlast : z ^ (m + 1) * algebraMap ℚ R (1 / ((m + 1).factorial : ℚ)) *
            M (Polynomial.derivative^[m + 1] (PowerSeries.coeff (m + 1 - (m + 1)) G')) =
          algebraMap ℚ R (1 / ((m + 1).factorial : ℚ)) * z ^ (m + 1) *
            M (Polynomial.derivative^[m + 1] (PowerSeries.coeff 0 G')) := by
        simp only [Nat.sub_self]
        ring
      rw [Finset.sum_congr rfl hterm, hlast, add_comm]
  have hL_decomp : ∀ G' : PowerSeries (Polynomial R),
      PowerSeries.mk (fun k => M (PowerSeries.coeff k
          (PowerSeries.rescale Polynomial.X (PowerSeries.exp (Polynomial R)) * G'))) =
        PowerSeries.mk (fun k => algebraMap ℚ R (1 / (k.factorial : ℚ)) *
            M (Polynomial.X ^ k * PowerSeries.coeff 0 G')) +
          PowerSeries.X *
            PowerSeries.mk (fun k => M (PowerSeries.coeff k
              (PowerSeries.rescale Polynomial.X (PowerSeries.exp (Polynomial R)) *
                (PowerSeries.mk fun j => PowerSeries.coeff (j + 1) G')))) := by
    intro G'
    have halgC : ∀ q : ℚ, algebraMap ℚ (Polynomial R) q =
        Polynomial.C (algebraMap ℚ R q) := by
      intro q
      rw [← Polynomial.algebraMap_apply, IsScalarTower.algebraMap_apply ℚ R (Polynomial R) q]
    ext k
    cases k with
    | zero =>
      have h0 : PowerSeries.coeff 0
            (PowerSeries.rescale Polynomial.X (PowerSeries.exp (Polynomial R)) * G') =
          PowerSeries.coeff 0 G' := by
        rw [PowerSeries.coeff_mul]
        simp [PowerSeries.coeff_rescale]
      simp only [PowerSeries.coeff_mk, map_add]
      rw [h0]
      simp
    | succ m =>
      simp only [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_succ_X_mul]
      have hcoeff : PowerSeries.coeff (m + 1)
            (PowerSeries.rescale Polynomial.X (PowerSeries.exp (Polynomial R)) * G') =
          PowerSeries.coeff (m + 1)
              (PowerSeries.rescale Polynomial.X (PowerSeries.exp (Polynomial R))) *
            PowerSeries.coeff 0 G' +
            PowerSeries.coeff m
              (PowerSeries.rescale Polynomial.X (PowerSeries.exp (Polynomial R)) *
                (PowerSeries.mk fun j => PowerSeries.coeff (j + 1) G')) := by
        conv_lhs => rw [hGdecomp G']
        rw [mul_add, map_add, PowerSeries.coeff_mul_C]
        congr 1
        have hmul : PowerSeries.rescale Polynomial.X (PowerSeries.exp (Polynomial R)) *
              (PowerSeries.X *
                (PowerSeries.mk fun j => PowerSeries.coeff (j + 1) G')) =
            PowerSeries.X *
              (PowerSeries.rescale Polynomial.X (PowerSeries.exp (Polynomial R)) *
                (PowerSeries.mk fun j => PowerSeries.coeff (j + 1) G')) := by ring
        rw [hmul, PowerSeries.coeff_succ_X_mul]
      rw [hcoeff, hM_add]
      congr 1
      rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, halgC,
        show (Polynomial.X ^ (m + 1) *
              Polynomial.C (algebraMap ℚ R (1 / ((m + 1).factorial : ℚ)))) *
            PowerSeries.coeff 0 G' =
          Polynomial.C (algebraMap ℚ R (1 / ((m + 1).factorial : ℚ))) *
            (Polynomial.X ^ (m + 1) * PowerSeries.coeff 0 G') from by ring, hM_C]
  have hR_decomp : ∀ G' : PowerSeries (Polynomial R),
      PowerSeries.subst (PowerSeries.C (algebraMap ℚ R (1 / 2) * z) * PowerSeries.X ^ 2)
            (PowerSeries.exp R) *
          PowerSeries.mk (fun k => M (∑ ij ∈ Finset.antidiagonal k,
            Polynomial.C (z ^ ij.1 * algebraMap ℚ R (1 / (ij.1.factorial : ℚ))) *
              Polynomial.derivative^[ij.1] (PowerSeries.coeff ij.2 G'))) =
        PowerSeries.mk (fun k => algebraMap ℚ R (1 / (k.factorial : ℚ)) *
            M (Polynomial.X ^ k * PowerSeries.coeff 0 G')) +
          PowerSeries.X *
            (PowerSeries.subst (PowerSeries.C (algebraMap ℚ R (1 / 2) * z) * PowerSeries.X ^ 2)
                (PowerSeries.exp R) *
              PowerSeries.mk (fun k => M (∑ ij ∈ Finset.antidiagonal k,
                Polynomial.C (z ^ ij.1 * algebraMap ℚ R (1 / (ij.1.factorial : ℚ))) *
                  Polynomial.derivative^[ij.1]
                    (PowerSeries.coeff ij.2
                      (PowerSeries.mk fun j => PowerSeries.coeff (j + 1) G'))))) := by
    intro G'
    rw [hS_decomp G', mul_add,
      ← hI (PowerSeries.coeff 0 G').natDegree (PowerSeries.coeff 0 G') le_rfl]
    congr 1
    ring
  have hmain : ∀ (k : ℕ) (G' : PowerSeries (Polynomial R)),
      PowerSeries.coeff k
          (PowerSeries.mk (fun k => M (PowerSeries.coeff k
            (PowerSeries.rescale Polynomial.X (PowerSeries.exp (Polynomial R)) * G')))) =
        PowerSeries.coeff k
          (PowerSeries.subst (PowerSeries.C (algebraMap ℚ R (1 / 2) * z) * PowerSeries.X ^ 2)
              (PowerSeries.exp R) *
            PowerSeries.mk (fun k => M (∑ ij ∈ Finset.antidiagonal k,
              Polynomial.C (z ^ ij.1 * algebraMap ℚ R (1 / (ij.1.factorial : ℚ))) *
                Polynomial.derivative^[ij.1] (PowerSeries.coeff ij.2 G')))) := by
    intro k
    induction k with
    | zero =>
      intro G'
      rw [hL_decomp G', hR_decomp G']
      simp
    | succ m IH =>
      intro G'
      rw [hL_decomp G', hR_decomp G']
      simp only [map_add, PowerSeries.coeff_succ_X_mul]
      rw [IH (PowerSeries.mk fun j => PowerSeries.coeff (j + 1) G')]
  ext k
  exact hmain k G

end HodgeAtoms
