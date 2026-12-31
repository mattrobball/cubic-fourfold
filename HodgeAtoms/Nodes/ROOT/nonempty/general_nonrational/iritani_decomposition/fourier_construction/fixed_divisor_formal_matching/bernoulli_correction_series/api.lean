module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.bernoulli_correction_series
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.bernoulli_correction_series

public section

/-- The Bernoulli correction series has zero constant term. -/
theorem bernoulliCorrectionSeries_constantCoeff :
    PowerSeries.constantCoeff bernoulliCorrectionSeries = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, bernoulliCorrectionSeries,
    PowerSeries.coeff_mk]
  simp

/-- The coefficient of degree `n` of the Bernoulli correction series is
`B_(n+1) / ((n+1)n)` when `n` is odd and vanishes when `n` is even. -/
theorem bernoulliCorrectionSeries_coeff (n : ℕ) :
    PowerSeries.coeff n bernoulliCorrectionSeries =
      if Odd n then bernoulli (n + 1) / (((n + 1 : ℕ) : ℚ) * (n : ℚ)) else 0 := by
  rw [bernoulliCorrectionSeries, PowerSeries.coeff_mk]
  split_ifs with hn
  · have hpos : 0 < n := by
      rcases hn with ⟨m, rfl⟩
      omega
    rw [bernoulliPowerSeries, PowerSeries.coeff_mk]
    change bernoulli (n + 1) / (Nat.factorial (n + 1) : ℚ) *
        (Nat.factorial (n - 1) : ℚ) = _
    have hfac : (Nat.factorial (n + 1) : ℚ) =
        ((n + 1 : ℕ) : ℚ) * (n : ℚ) * (Nat.factorial (n - 1) : ℚ) := by
      have h1 : Nat.factorial (n + 1) = (n + 1) * Nat.factorial n :=
        Nat.factorial_succ n
      have h2 : Nat.factorial n = n * Nat.factorial (n - 1) := by
        have := Nat.factorial_succ (n - 1)
        simpa [show n - 1 + 1 = n by omega] using this
      rw [h1, h2]
      push_cast
      ring
    have hfac0 : (Nat.factorial (n - 1) : ℚ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (n - 1)
    have hden : (((n + 1 : ℕ) : ℚ) * (n : ℚ)) ≠ 0 := by
      have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hpos)
      positivity
    rw [hfac]
    field_simp [hfac0, hden]
  · rfl

end
