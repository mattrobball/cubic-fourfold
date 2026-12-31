module

public import HodgeAtoms.Nodes.Concepts.BernoulliStirlingStationaryExpansion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.bernoulli_correction_series
import all HodgeAtoms.Nodes.Concepts.BernoulliStirlingStationaryExpansion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.bernoulli_correction_series.api

public section

/-- The Bernoulli–Stirling stationary expansion has constant term `1`. -/
theorem bernoulliStirlingStationaryExpansion_constantCoeff :
    PowerSeries.constantCoeff bernoulliStirlingStationaryExpansion = 1 := by
  rw [bernoulliStirlingStationaryExpansion]
  have h : PowerSeries.constantCoeff (-bernoulliCorrectionSeries) = 0 := by
    rw [map_neg, bernoulliCorrectionSeries_constantCoeff, neg_zero]
  have := PowerSeries.constantCoeff_subst_of_constantCoeff_zero (S := ℚ) h (PowerSeries.exp ℚ)
  simp at this
  exact this

/-- The defining identity of the Bernoulli–Stirling stationary expansion:
it is the exponential of `-Bcal`. -/
theorem bernoulliStirlingStationaryExpansion_eq :
    bernoulliStirlingStationaryExpansion =
      PowerSeries.subst (-bernoulliCorrectionSeries) (PowerSeries.exp ℚ) := by
  rw [bernoulliStirlingStationaryExpansion]

end
