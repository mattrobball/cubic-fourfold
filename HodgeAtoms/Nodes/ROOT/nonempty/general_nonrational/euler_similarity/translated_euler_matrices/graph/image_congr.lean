module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion

public section

namespace HodgeAtoms

open BlowupCoefficientRings

/-- The property of being a Novikov image of an element `x` of a cone-bulk completion depends only
on the family of scalar Laurent coefficients of the cone bulk coefficients of `x` at even bulk
monomials. -/
theorem IsNovikovImage.congr_coeff
    {S₀ : Type} [CommRing S₀] [Algebra ℂ S₀] {GS : ℤ → Submodule ℂ S₀}
    {Amb : Type} [AddCommMonoid Amb] {QW : AddSubmonoid Amb} {degM : QW →+ ℤ}
    {wt : QW →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    {data : ConeBulkCompletionData ℂ S₀ GS QW degM wt d}
    {lc : ℤ → S₀ →ₗ[ℂ] ℂ} {m₀ : ℕ}
    {MY : Type} [AddCommMonoid MY] {emb : MY →+ Amb} {energy : MY →+ ℝ}
    {σ : Type} {hb : σ → {a : ℕ // 0 < a}} {heven : ∀ H, Even (d (hb H))}
    {x y : degreewiseBulkCoordinateCompletion data.quotData}
    {s : MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy)}
    (hc : ∀ (J : σ →₀ ℕ) (c : QW) (k : ℤ), let mb :=
        (J.mapDomain (fun i => (⟨hb i, heven i⟩ :
          {a : {n : ℕ // 0 < n} // Even (d a)})),
          (∅ : Finset {a : {n : ℕ // 0 < n} // Odd (d a)}));
      lc k (coneBulkCoefficient data c mb x) = lc k (coneBulkCoefficient data c mb y)) :
    IsNovikovImage data lc m₀ emb energy hb heven x s ↔
      IsNovikovImage data lc m₀ emb energy hb heven y s := by
  constructor
  · intro h J β n
    have hh := h J β n
    by_cases hp : (m₀ : ℤ) ∣ n ∧ ∃ c : QW, (c : Amb) = emb β
    · rw [dite_eq_left hp] at hh
      rw [dite_eq_left hp]
      rw [hh]
      exact hc J hp.2.choose (n / m₀)
    · rw [dite_eq_right hp] at hh
      rw [dite_eq_right hp]
      exact hh
  · intro h J β n
    have hh := h J β n
    by_cases hp : (m₀ : ℤ) ∣ n ∧ ∃ c : QW, (c : Amb) = emb β
    · rw [dite_eq_left hp] at hh
      rw [dite_eq_left hp]
      rw [hh]
      exact (hc J hp.2.choose (n / m₀)).symm
    · rw [dite_eq_right hp] at hh
      rw [dite_eq_right hp]
      exact hh

end HodgeAtoms
