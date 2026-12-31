module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.PowerSeries.Substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.bernoulli_correction_series
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.bernoulli_correction_series.api
import TauCeti.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public section

/-- The coefficientwise formal difference identity for the Bernoulli correction
series under a unit shift: composing `Bcal` with `X ↦ X/(1-X)` and subtracting
`Bcal` gives the power series whose `X^0` and `X^1` coefficients vanish and
whose `X^n` coefficient is `(n-1)/(2n(n+1))` for every `n ≥ 2`. Equivalently
`Bcal(x/(1-x)) - Bcal(x) = -1 - (x^{-1} - 1/2) log(1-x)` after expanding the
removable expression at zero (Lemma 2.1, equation (2.1) of the formal matching
route). This is the coefficientwise formal identity behind the parent node's
finite-difference relation. The `ℚ[[X]]` identity below is coefficientwise
via `PowerSeries.ext`: the `0`-th and `1`-st coefficients vanish and for
`n ≥ 2` the coefficient is `(n-1)/(2n(n+1))`. -/
@[blueprint "change.5ad1f60579156e9a7181579c.child1"]
theorem bernoulliCorrectionSeriesUnitShiftDifference :
    PowerSeries.subst
        (PowerSeries.mk fun n => if n = 0 then 0 else (1 : ℚ))
        bernoulliCorrectionSeries
      - bernoulliCorrectionSeries
      = PowerSeries.mk fun n =>
          if n < 2 then 0 else ((n - 1 : ℚ) / (2 * n * (n + 1))) := by
  classical
  set g : PowerSeries ℚ := PowerSeries.mk fun n => if n = 0 then 0 else (1 : ℚ) with hgdef
  have hg : g = PowerSeries.X * PowerSeries.mk (fun _ : ℕ => (1 : ℚ)) := by
    ext n
    rcases n with _ | n
    · simp [hgdef]
    · simp [hgdef]
  have hg_const : PowerSeries.constantCoeff g = 0 := by
    rw [hg]
    simp
  have hbcal : ∀ k : ℕ, PowerSeries.coeff k bernoulliCorrectionSeries =
      if Odd k then bernoulli (k + 1) / (((k + 1 : ℕ) : ℚ) * (k : ℚ)) else 0 :=
    bernoulliCorrectionSeries_coeff
  have hgpow : ∀ (d n : ℕ), 0 < n →
      PowerSeries.coeff n (g ^ d) =
        if d = 0 then 0
        else if d ≤ n then (Nat.choose (n - 1) (d - 1) : ℚ) else 0 := by
    intro d n hn
    rcases d with _ | d
    · simp [pow_zero, PowerSeries.coeff_one, Nat.ne_of_gt hn]
    · have hpowmk : (PowerSeries.mk fun _ : ℕ => (1 : ℚ)) ^ (d + 1) =
          PowerSeries.mk (fun j => (Nat.choose (d + j) d : ℚ)) := by
        have hfun : (fun _ : ℕ => (1 : ℚ)) = (1 : ℕ → ℚ) := by
          funext x; simp
        rw [hfun]
        exact PowerSeries.mk_one_pow_eq_mk_choose_add (S := ℚ) d
      have hgpow' : g ^ (d + 1) =
          PowerSeries.X ^ (d + 1) *
            PowerSeries.mk (fun j => (Nat.choose (d + j) d : ℚ)) := by
        rw [hg, mul_pow, hpowmk]
      rw [hgpow', PowerSeries.coeff_X_pow_mul']
      by_cases hle : d + 1 ≤ n
      · simp only [hle, if_true, Nat.succ_ne_zero]
        rw [PowerSeries.coeff_mk]
        have hdm : d + (n - (d + 1)) = n - 1 := by omega
        rw [hdm]
        simp [show d + 1 - 1 = d by omega]
      · simp only [hle, if_false, Nat.succ_ne_zero]
  have hsub_coeff : ∀ n : ℕ,
      PowerSeries.coeff n (bernoulliCorrectionSeries.subst g) =
        ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff k bernoulliCorrectionSeries * PowerSeries.coeff n (g ^ k) := by
    intro n
    rw [PowerSeries.coeff_subst_eq_sum_range bernoulliCorrectionSeries hg_const n]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [smul_eq_mul]
  have hfac_choose : ∀ (n k : ℕ), 1 ≤ k → k < n →
      (Nat.choose (n - 1) (k - 1) : ℚ) / (((k + 1 : ℕ) : ℚ) * (k : ℚ)) =
        (Nat.choose (n + 1) (k + 1) : ℚ) / ((n : ℚ) * ((n + 1 : ℕ) : ℚ)) := by
    intro n k hk1 hkn
    have h1 := Nat.choose_mul_factorial_mul_factorial (n := n - 1) (k := k - 1)
      (by omega : k - 1 ≤ n - 1)
    have h2 := Nat.choose_mul_factorial_mul_factorial (n := n + 1) (k := k + 1)
      (by omega : k + 1 ≤ n + 1)
    have hn_sub : n - 1 - (k - 1) = n - k := by omega
    rw [hn_sub] at h1
    have hnsub2 : n + 1 - (k + 1) = n - k := by omega
    rw [hnsub2] at h2
    have hcast1 : ((Nat.choose (n - 1) (k - 1) : ℕ) : ℚ) *
        ((Nat.factorial (k - 1) : ℕ) : ℚ) * ((Nat.factorial (n - k) : ℕ) : ℚ) =
        ((Nat.factorial (n - 1) : ℕ) : ℚ) := by
      exact_mod_cast h1
    have hcast2 : ((Nat.choose (n + 1) (k + 1) : ℕ) : ℚ) *
        ((Nat.factorial (k + 1) : ℕ) : ℚ) * ((Nat.factorial (n - k) : ℕ) : ℚ) =
        ((Nat.factorial (n + 1) : ℕ) : ℚ) := by
      exact_mod_cast h2
    have hf1 : ((Nat.factorial (k - 1) : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (k - 1)
    have hf2 : ((Nat.factorial (n - k) : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (n - k)
    have hf3 : ((Nat.factorial (k + 1) : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (k + 1)
    have hnfac : ((Nat.factorial (n + 1) : ℕ) : ℚ) =
        ((n + 1 : ℕ) : ℚ) * (n : ℚ) * ((Nat.factorial (n - 1) : ℕ) : ℚ) := by
      have h1 : Nat.factorial (n + 1) = (n + 1) * Nat.factorial n :=
        Nat.factorial_succ n
      have h2 : Nat.factorial n = n * Nat.factorial (n - 1) := by
        have := Nat.factorial_succ (n - 1)
        simpa [show n - 1 + 1 = n by omega] using this
      rw [h1, h2]
      push_cast
      ring
    have hkfac : ((Nat.factorial (k + 1) : ℕ) : ℚ) =
        ((k + 1 : ℕ) : ℚ) * (k : ℚ) * ((Nat.factorial (k - 1) : ℕ) : ℚ) := by
      have h1 : Nat.factorial (k + 1) = (k + 1) * Nat.factorial k :=
        Nat.factorial_succ k
      have h2 : Nat.factorial k = k * Nat.factorial (k - 1) := by
        have := Nat.factorial_succ (k - 1)
        simpa [show k - 1 + 1 = k by omega] using this
      rw [h1, h2]
      push_cast
      ring
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hn10 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hk10 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hc1 : ((Nat.choose (n - 1) (k - 1) : ℕ) : ℚ) =
        ((Nat.factorial (n - 1) : ℕ) : ℚ) /
          (((Nat.factorial (k - 1) : ℕ) : ℚ) * ((Nat.factorial (n - k) : ℕ) : ℚ)) := by
      field_simp [hf1, hf2]
      linear_combination hcast1
    have hc2 : ((Nat.choose (n + 1) (k + 1) : ℕ) : ℚ) =
        ((Nat.factorial (n + 1) : ℕ) : ℚ) /
          (((Nat.factorial (k + 1) : ℕ) : ℚ) * ((Nat.factorial (n - k) : ℕ) : ℚ)) := by
      field_simp [hf3, hf2]
      linear_combination hcast2
    rw [hc1, hc2, hnfac, hkfac]
    field_simp [hf1, hf2, hn0, hn10, hk0, hk10]
  ext n
  rcases n with _ | n
  · rw [map_sub, hsub_coeff 0, PowerSeries.coeff_mk]
    simp [hbcal 0]
  · set N := n + 1 with hNdef
    have hN1 : 1 ≤ N := by omega
    rw [map_sub, hsub_coeff N, Finset.sum_range_succ]
    have hgN : PowerSeries.coeff N (g ^ N) = 1 := by
      rw [hgpow N N (by omega)]
      simp
    rw [hgN, mul_one, add_sub_cancel_right, PowerSeries.coeff_mk]
    have hsumeq : (∑ k ∈ Finset.range N,
          PowerSeries.coeff k bernoulliCorrectionSeries * PowerSeries.coeff N (g ^ k))
        = ∑ k ∈ Finset.range N,
            if Odd k then
              bernoulli (k + 1) * (Nat.choose (N - 1) (k - 1) : ℚ) /
                (((k + 1 : ℕ) : ℚ) * (k : ℚ))
            else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hbcal k]
      by_cases hkodd : Odd k
      · simp only [hkodd, if_true]
        rw [hgpow k N (by omega)]
        have hkne : k ≠ 0 := by
          intro hk0
          subst hk0
          simp at hkodd
        have hkle : k ≤ N := by
          have := Finset.mem_range.mp hk
          omega
        simp [hkne, hkle]
        ring
      · simp [hkodd]
    rw [hsumeq]
    have hsum_shift : (∑ k ∈ Finset.range N,
          if Odd k then
            bernoulli (k + 1) * (Nat.choose (N - 1) (k - 1) : ℚ) /
              (((k + 1 : ℕ) : ℚ) * (k : ℚ))
          else 0)
        = ∑ j ∈ Finset.range (N - 1),
            bernoulli (j + 2) * (Nat.choose (N + 1) (j + 2) : ℚ) /
              ((N : ℚ) * ((N + 1 : ℕ) : ℚ)) := by
      have hrange : Finset.range N = Finset.range ((N - 1) + 1) := by
        rw [show N - 1 + 1 = N by omega]
      rw [hrange, Finset.sum_range_succ']
      have h0 : ¬ Odd (0 : ℕ) := by simp
      simp [h0]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < N - 1 := Finset.mem_range.mp hj
      have hk1 : 1 ≤ j + 1 := by omega
      have hkn : j + 1 < N := by omega
      by_cases hodd : Odd (j + 1)
      · simp only [hodd, if_true]
        have hidx : j + 1 + 1 = j + 2 := by omega
        rw [hidx]
        have hfac := hfac_choose N (j + 1) hk1 hkn
        have hsub : j + 1 - 1 = j := by omega
        rw [hsub] at hfac
        push_cast at hfac
        have hfac' : (Nat.choose (N - 1) j : ℚ) /
            ((↑j + 1 + 1) * (↑j + 1)) =
              (Nat.choose (N + 1) (j + 2) : ℚ) / (↑N * (↑N + 1)) := by
          simpa using hfac
        calc bernoulli (j + 2) * (Nat.choose (N - 1) j : ℚ) /
              ((↑j + 1 + 1) * (↑j + 1))
            = bernoulli (j + 2) * ((Nat.choose (N - 1) j : ℚ) /
                ((↑j + 1 + 1) * (↑j + 1))) := by ring
            _ = bernoulli (j + 2) * ((Nat.choose (N + 1) (j + 2) : ℚ) /
                (↑N * (↑N + 1))) := by rw [hfac']
            _ = bernoulli (j + 2) * (Nat.choose (N + 1) (j + 2) : ℚ) /
                (↑N * (↑N + 1)) := by ring
      · simp only [hodd, if_false]
        have hodd2 : Odd (j + 2) := by
          rcases Nat.even_or_odd (j + 1) with hev | hodd'
          · rcases hev with ⟨m, hm⟩
            exact ⟨m, by omega⟩
          · exact absurd hodd' hodd
        have hgt : 1 < j + 2 := by omega
        rw [bernoulli_eq_zero_of_odd hodd2 hgt]
        ring
    rw [hsum_shift]
    have htail : (∑ m ∈ Finset.range (N - 1),
          ((N + 1).choose (m + 2) : ℚ) * bernoulli (m + 2)) = (N - 1 : ℚ) / 2 := by
      have hsumB := sum_bernoulli (N + 1)
      rw [if_neg (by omega : N + 1 ≠ 1)] at hsumB
      have hsplit : (∑ j ∈ Finset.range (N + 1), ((N + 1).choose j : ℚ) * bernoulli j) =
          (1 : ℚ) + ((N + 1 : ℕ) : ℚ) * bernoulli 1 +
            ∑ m ∈ Finset.range (N - 1),
              ((N + 1).choose (m + 2) : ℚ) * bernoulli (m + 2) := by
        have hrange : Finset.range (N + 1) = Finset.range ((N - 1) + 2) := by
          rw [show N - 1 + 2 = N + 1 by omega]
        rw [hrange, Finset.sum_range_succ']
        have hshift : (∑ j ∈ Finset.range ((N - 1) + 1),
              ((N + 1).choose (j + 1) : ℚ) * bernoulli (j + 1)) =
            ((N + 1).choose 1 : ℚ) * bernoulli 1 +
              ∑ m ∈ Finset.range (N - 1),
                ((N + 1).choose (m + 2) : ℚ) * bernoulli (m + 2) := by
          rw [Finset.sum_range_succ', add_comm]
        rw [hshift]
        simp [Nat.choose_zero_right, Nat.choose_one_right]
        ring
      rw [hsplit] at hsumB
      rw [bernoulli_one] at hsumB
      have hcastN : ((N + 1 : ℕ) : ℚ) = (N : ℚ) + 1 := by push_cast; ring
      rw [hcastN] at hsumB
      have hsumB' : (1 : ℚ) + ((N : ℚ) + 1) * (-2⁻¹) +
          ∑ m ∈ Finset.range (N - 1),
            ((N + 1).choose (m + 2) : ℚ) * bernoulli (m + 2) = 0 := by
        simpa using hsumB
      linarith
    have hsum_val : (∑ j ∈ Finset.range (N - 1),
          bernoulli (j + 2) * (Nat.choose (N + 1) (j + 2) : ℚ) /
            ((N : ℚ) * ((N + 1 : ℕ) : ℚ)))
        = ((N : ℚ) - 1) / (2 * (N : ℚ) * ((N : ℚ) + 1)) := by
      rw [← Finset.sum_div]
      have hnum : (∑ j ∈ Finset.range (N - 1),
            bernoulli (j + 2) * (Nat.choose (N + 1) (j + 2) : ℚ)) =
          ((N : ℚ) - 1) / 2 := by
        rw [← htail]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hnum]
      have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      have hN10 : ((N + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      rw [show ((N + 1 : ℕ) : ℚ) = (N : ℚ) + 1 by push_cast; ring]
      have hNp1 : (N : ℚ) + 1 ≠ 0 := by positivity
      field_simp [hN0, hNp1]
    rw [hsum_val]
    split_ifs with hNlt
    · have hNle : N ≤ 1 := by omega
      have hN1' : N = 1 := le_antisymm hNle hN1
      rw [hN1']
      norm_num
    · rfl

end
