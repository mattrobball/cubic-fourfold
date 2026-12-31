module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import Mathlib.Basic.Complex.Basic

public section

/-- If each `d₀ i` has `Q⁰` coefficient `a i`, then the shifted series
`q i = d₀ i - a i • 1` has zero `Q⁰` coefficient. -/
@[blueprint "ROOT.nonempty.general_nonrational.base_map_injective.recentered_pullback_complex_pairings.least_energy_injectivity.shifted_series_coeff_zero"]
theorem shifted_series_coeff_zero
    {M K τ : Type*} [AddCommMonoid M] [Field K] [Algebra ℂ K]
    (energy : M →+ ℝ)
    (a : τ → ℂ)
    (d₀ : τ → TauCeti.NovikovSeries K M energy)
    (hd₀ : ∀ i, (d₀ i).coeff 0 = algebraMap ℂ K (a i)) (i : τ) :
    (d₀ i - algebraMap K (TauCeti.NovikovSeries K M energy)
      (algebraMap ℂ K (a i))).coeff 0 = 0 := by
  simp [TauCeti.NovikovSeries.algebraMap_apply, hd₀ i]

end
