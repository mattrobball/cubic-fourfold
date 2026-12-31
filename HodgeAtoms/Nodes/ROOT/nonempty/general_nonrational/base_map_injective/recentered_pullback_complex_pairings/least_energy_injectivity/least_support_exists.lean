module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Finite.Lemmas

public section

namespace HodgeAtoms.Nodes

@[blueprint "ROOT.nonempty.general_nonrational.base_map_injective.recentered_pullback_complex_pairings.least_energy_injectivity.least_support_exists"]
theorem least_support_exists
    {M : Type*} [AddCommMonoid M]
    (ω : M → ℝ)
    (_hω_add : ∀ α β, ω (α + β) = ω α + ω β)
    (_hω_zero : ω 0 = 0)
    (_hω_pos : ∀ δ, δ ≠ 0 → 0 < ω δ)
    (hω_sublevel_finite : ∀ E : ℝ, {δ : M | ω δ ≤ E}.Finite)
    (S : Set M) (hS : S.Nonempty) :
    ∃ β ∈ S, ∀ γ ∈ S, ω β ≤ ω γ := by
  classical
  rcases hS with ⟨γ₀, hγ₀⟩
  let T : Set M := {δ | δ ∈ S ∧ ω δ ≤ ω γ₀}
  have hTfin : T.Finite := (hω_sublevel_finite (ω γ₀)).subset (by
    intro δ hδ
    exact hδ.2)
  have hTne : T.Nonempty := ⟨γ₀, hγ₀, le_rfl⟩
  obtain ⟨β, hβ, hmin⟩ := T.exists_min_image ω hTfin hTne
  refine ⟨β, hβ.1, ?_⟩
  intro γ hγ
  by_contra hβγ
  have hγβ : ω γ < ω β := lt_of_not_ge hβγ
  exact hβγ (hmin γ ⟨hγ, le_trans hγβ.le hβ.2⟩)

end HodgeAtoms.Nodes
