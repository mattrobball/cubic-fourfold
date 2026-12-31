module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import Mathlib.RingTheory.LaurentSeries
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient

@[expose] public section

open scoped TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

/-- `s ∈ S = K[[M_Y]][[t̃]]` (`K = ℂ((T))`, `T = 𝔮^(-1/N)`, Novikov series over `M_Y` in the
middle) is the image of `x` in a cone-bulk completion `S₀[[Q_W, b]]` (`Q_W ⊆ Amb`, with
coefficients `S₀`, e.g. `ℂ[z]((a))`, `a = 𝔮^(-1/𝔰)`, `N = 𝔰 m₀`) under
`z ↦ 0`, `a ↦ T^m₀`, `Q_W^c ↦ Q^β` when `c = ι β`, `Q_W^c ↦ 0` when `c` is not in the image of `ι`,
`b_(hb H) ↦ t̃_H`, and every other bulk coordinate `↦ 0`: for every exponent `I` of `t̃`, every
`β ∈ M_Y` and every `n ∈ ℤ`, the coefficient of `T^n Q^β t̃^I` in `s` is `lc k` (the coefficient of
`z^0 a^k`) of the coefficient (`coneBulkCoefficient`) of `x` at `Q_W^(ι β) b^I` when `n = m₀ k`
and `ι β ∈ Q_W` (the class `c ∈ Q_W` with `c = ι β` is unique), and `0` otherwise. The coordinates `b_(hb H)` are even (`heven`). -/
@[blueprint "ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image"]
def IsNovikovImage
    {S₀ : Type} [CommRing S₀] [Algebra ℂ S₀] {GS : ℤ → Submodule ℂ S₀}
    {Amb : Type} [AddCommMonoid Amb] {QW : AddSubmonoid Amb} {degM : QW →+ ℤ}
    {wt : QW →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S₀ GS QW degM wt d)
    (lc : ℤ → S₀ →ₗ[ℂ] ℂ) (m₀ : ℕ)
    {MY : Type} [AddCommMonoid MY] (ι : MY →+ Amb) (energy : MY →+ ℝ)
    {σ : Type} (hb : σ → {a : ℕ // 0 < a}) (heven : ∀ H, Even (d (hb H)))
    (x : degreewiseBulkCoordinateCompletion data.quotData)
    (s : MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy)) : Prop :=
  open Classical in
  ∀ (I : σ →₀ ℕ) (β : MY) (n : ℤ),
    ((MvPowerSeries.coeff I s).coeff β).coeff n =
      if h : (m₀ : ℤ) ∣ n ∧ ∃ c : QW, (c : Amb) = ι β then
        lc (n / m₀) (coneBulkCoefficient data h.2.choose
          (I.mapDomain (fun H => (⟨hb H, heven H⟩ : {a : {n : ℕ // 0 < n} // Even (d a)})),
            ∅) x)
      else 0

end HodgeAtoms
