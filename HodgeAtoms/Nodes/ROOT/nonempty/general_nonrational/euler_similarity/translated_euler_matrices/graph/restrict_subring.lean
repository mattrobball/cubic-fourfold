module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap

public section

namespace HodgeAtoms

/-- A translated Euler coefficient map on a subring `R₂` restricts along `Subring.inclusion` to
any smaller subring `R₁ ≤ R₂` with the same data. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.restrict_subring"]
theorem IsTranslatedEulerCoefficientMap.restrictSubring
    {M MY U J σ : Type} [AddCommMonoid M] [AddCommMonoid MY] [Fintype J]
    {ω : M →+ ℝ} {ωY : MY →+ ℝ}
    {R₁ R₂ : Subring (TauCeti.NovikovSeries (MvPowerSeries U ℂ) M ω)}
    (hle : R₁ ≤ R₂)
    {push : M →+ MY} {exponent : M →+ ℤ} {pairing : J → M →+ ℂ}
    {bulk : U → MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY)}
    {divisor : J → MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY)}
    {constant : J → ℂ}
    {ψ : R₂ →+* MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY)}
    (h : IsTranslatedEulerCoefficientMap ω ωY R₂ push exponent pairing bulk divisor constant ψ) :
    IsTranslatedEulerCoefficientMap ω ωY R₁ push exponent pairing bulk divisor constant
      (ψ.comp (Subring.inclusion hle)) :=
  { polynomialCoefficients := fun f δ => h.polynomialCoefficients (Subring.inclusion hle f) δ
    divisorAtOrigin := h.divisorAtOrigin
    divisorExpSummable := h.divisorExpSummable
    coefficients := fun f p hp I β => h.coefficients (Subring.inclusion hle f) p hp I β }

end HodgeAtoms
