module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_at
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_at

/-!
# API for `ConeComplex.Subdivision.IsSmoothStarSubdivisionAt`
-/

public section

namespace HodgeAtoms

universe u

/-- The defining condition of a smooth star subdivision at `(c₀, τ)`, spelled out. -/
theorem ConeComplex.Subdivision.isSmoothStarSubdivisionAt_iff {K : ConeComplex.{u}}
    {Δ' Δ : K.Subdivision} (hΔ : ∀ c, (Δ.fan c).IsRegular)
    (c₀ : K.Cell) (τ : PointedCone ℝ (K.rays c₀ → ℝ))
    (hτ : τ ∈ (Δ.fan c₀).cones) (hτne : τ ≠ ⊥)
    (hτpos : ∃ v ∈ τ, ∀ r, 0 < v r) :
    Δ'.IsSmoothStarSubdivisionAt Δ hΔ c₀ τ hτ hτne hτpos ↔
      ∀ c : K.Cell,
        (∀ (h : K.rays c₀ ⊆ K.rays c), K.faceLE c₀ c →
          ∀ (σ : PointedCone ℝ (K.rays c → ℝ)) (hσ : σ ∈ (Δ.fan c).cones),
            (∀ v ∈ σ, ∀ r : K.rays c, r.1 ∉ K.rays c₀ → v r = 0) →
            σ.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) = τ →
            Δ'.fan c = (Δ.fan c).starSubdivisionAlong (hΔ c) hσ) ∧
        ((¬ ∃ (h : K.rays c₀ ⊆ K.rays c), K.faceLE c₀ c ∧
            ∃ σ ∈ (Δ.fan c).cones,
              (∀ v ∈ σ, ∀ r : K.rays c, r.1 ∉ K.rays c₀ → v r = 0) ∧
              σ.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h)) = τ) →
          Δ'.fan c = Δ.fan c) :=
  Iff.rfl

end HodgeAtoms
