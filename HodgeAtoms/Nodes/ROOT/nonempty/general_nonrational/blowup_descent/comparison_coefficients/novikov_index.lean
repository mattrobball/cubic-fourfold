module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion
public import Mathlib.RingTheory.LaurentSeries

public section

namespace HodgeAtoms

open BlowupCoefficientRings

/-- PIECE 4 -/
theorem IsNovikovImage.congr_index
    {S₀ : Type} [CommRing S₀] [Algebra ℂ S₀] {GS : ℤ → Submodule ℂ S₀}
    {Amb : Type} [AddCommMonoid Amb] {QW : AddSubmonoid Amb} {degM : QW →+ ℤ}
    {wt : QW →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    {data : ConeBulkCompletionData ℂ S₀ GS QW degM wt d}
    {lc : ℤ → S₀ →ₗ[ℂ] ℂ} {m₀ m₁ : ℕ}
    {MY : Type} [AddCommMonoid MY] {emb : MY →+ Amb} {energy : MY →+ ℝ}
    {σ : Type} {hb : σ → {a : ℕ // 0 < a}} {heven : ∀ H, Even (d (hb H))}
    {x : degreewiseBulkCoordinateCompletion data.quotData}
    {s : MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy)}
    (h : IsNovikovImage data lc m₀ emb energy hb heven x s) (hm : m₀ = m₁) :
    IsNovikovImage data lc m₁ emb energy hb heven x s := by
  subst hm
  exact h

end HodgeAtoms
