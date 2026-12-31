module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap

public section

open scoped MvPowerSeries.WithPiTopology

namespace HodgeAtoms

/-- A translated Euler coefficient map stays one when the bulk coordinates are replaced by
pointwise equal ones. -/
theorem IsTranslatedEulerCoefficientMap.congr_bulk
    {M MY U J σ : Type} [AddCommMonoid M] [AddCommMonoid MY] [Fintype J]
    {ω : M →+ ℝ} {ωY : MY →+ ℝ}
    {R : Subring (TauCeti.NovikovSeries (MvPowerSeries U ℂ) M ω)}
    {push : M →+ MY} {ex : M →+ ℤ} {pairing : J → M →+ ℂ}
    {bulk bulk' : U → MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY)}
    {divisor : J → MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY)}
    {c : J → ℂ} {ψ : R →+* MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY)}
    (h : IsTranslatedEulerCoefficientMap ω ωY R push ex pairing bulk divisor c ψ)
    (hb : ∀ v, bulk v = bulk' v) :
    IsTranslatedEulerCoefficientMap ω ωY R push ex pairing bulk' divisor c ψ := by
  obtain rfl : bulk = bulk' := funext hb
  exact h

end HodgeAtoms
