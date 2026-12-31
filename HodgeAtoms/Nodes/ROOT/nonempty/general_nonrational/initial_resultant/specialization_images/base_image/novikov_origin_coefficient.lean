module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image

public section

namespace HodgeAtoms

open BlowupCoefficientRings

/-- The zero curve and zero bulk coefficient of a Novikov image vanishes if the
same native coefficient in the cone-bulk completion vanishes. -/
@[blueprint "ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.base_image.novikov_origin_coefficient"]
theorem novikovOriginCoeff_eq_zero
    {R₀ : Type} [CommRing R₀] [Algebra ℂ R₀] {GS : ℤ → Submodule ℂ R₀}
    {Amb : Type} [AddCommMonoid Amb] {QW : AddSubmonoid Amb} {degM : QW →+ ℤ}
    {wt : QW →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ R₀ GS QW degM wt d)
    (lc : ℤ → R₀ →ₗ[ℂ] ℂ) (m₀ : ℕ)
    {M : Type} [AddCommMonoid M] (embed : M →+ Amb) (energy : M →+ ℝ)
    {U : Type} (hb : U → {a : ℕ // 0 < a}) (heven : ∀ i, Even (d (hb i)))
    {x : degreewiseBulkCoordinateCompletion data.quotData}
    {s : MvPowerSeries U (TauCeti.NovikovSeries (LaurentSeries ℂ) M energy)}
    (h : IsNovikovImage data lc m₀ embed energy hb heven x s)
    (hx : coneBulkCoefficient data 0 (0, ∅) x = 0) :
    (MvPowerSeries.coeff 0 s).coeff 0 = 0 := by
  classical
  apply HahnSeries.ext
  funext q
  rw [HahnSeries.coeff_zero]
  have hc := h (0 : U →₀ ℕ) 0 q
  by_cases hq : (m₀ : ℤ) ∣ q ∧ ∃ c : QW, (c : Amb) = embed 0
  · have hz : hq.2.choose = 0 := Subtype.ext (hq.2.choose_spec.trans (map_zero embed))
    rw [dif_pos hq, hz, Finsupp.mapDomain_zero, hx, map_zero] at hc
    exact hc
  · rwa [dif_neg hq] at hc

end HodgeAtoms
