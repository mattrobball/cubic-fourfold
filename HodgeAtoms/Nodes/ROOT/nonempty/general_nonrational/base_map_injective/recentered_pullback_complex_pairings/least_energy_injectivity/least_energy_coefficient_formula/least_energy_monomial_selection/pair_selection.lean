module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Real.Basic

public section

namespace HodgeAtoms.Nodes

@[blueprint "ROOT.nonempty.general_nonrational.base_map_injective.recentered_pullback_complex_pairings.least_energy_injectivity.least_energy_coefficient_formula.least_energy_monomial_selection.pair_selection"]
theorem pair_selection
    {M : Type*} [AddCommMonoid M]
    (ω : M → ℝ)
    (_hω_zero : ω 0 = 0)
    (hω_add : ∀ δ ε, ω (δ + ε) = ω δ + ω ε)
    (hω_pos : ∀ δ, δ ≠ 0 → 0 < ω δ)
    (β γ α : M)
    (hω_le : ω β ≤ ω γ)
    (hdecomp : γ + α = β) :
    α = 0 ∧ γ = β := by
  have hsum : ω γ + ω α ≤ ω γ + 0 := by
    calc
      ω γ + ω α = ω (γ + α) := (hω_add γ α).symm
      _ = ω β := congrArg ω hdecomp
      _ ≤ ω γ := hω_le
      _ = ω γ + 0 := by simp
  have hωα : ω α ≤ 0 := (add_le_add_iff_left (ω γ)).mp hsum
  have hαzero : α = 0 := by
    by_contra hαne
    exact (not_le_of_gt (hω_pos α hαne)) hωα
  constructor
  · exact hαzero
  · simpa [hαzero] using hdecomp

end HodgeAtoms.Nodes
