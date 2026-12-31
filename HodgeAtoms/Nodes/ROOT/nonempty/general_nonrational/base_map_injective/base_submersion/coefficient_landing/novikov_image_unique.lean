module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image

public section

namespace HodgeAtoms

open BlowupCoefficientRings

/-- An element of `S = K[[M_Y]][[t̃]]` is determined by its coefficients, so an element `x` of a
cone-bulk completion has at most one Novikov image (`IsNovikovImage`). -/
@[blueprint "ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image_unique"]
theorem isNovikovImage_unique
    {S₀ : Type} [CommRing S₀] [Algebra ℂ S₀] {GS : ℤ → Submodule ℂ S₀}
    {Amb : Type} [AddCommMonoid Amb] {QW : AddSubmonoid Amb} {degM : QW →+ ℤ}
    {wt : QW →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    {data : ConeBulkCompletionData ℂ S₀ GS QW degM wt d}
    {lc : ℤ → S₀ →ₗ[ℂ] ℂ} {m₀ : ℕ}
    {MY : Type} [AddCommMonoid MY] {ι : MY →+ Amb} {energy : MY →+ ℝ}
    {σ : Type} {hb : σ → {a : ℕ // 0 < a}} {heven : ∀ H, Even (d (hb H))}
    {x : degreewiseBulkCoordinateCompletion data.quotData}
    {s s' : MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy)}
    (h : IsNovikovImage data lc m₀ ι energy hb heven x s)
    (h' : IsNovikovImage data lc m₀ ι energy hb heven x s') : s = s' := by
  ext I : 1
  ext β : 1
  ext n
  rw [h I β n, h' I β n]

end HodgeAtoms
