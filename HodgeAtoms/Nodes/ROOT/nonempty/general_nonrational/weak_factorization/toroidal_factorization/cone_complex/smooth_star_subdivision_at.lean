module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision
public import TauCeti.Geometry.Toric.Algebraic.Fan.StarSubdivision

/-!
# Smooth star subdivision at a chosen cone

At a fixed cell `c₀` and a fixed nonzero cone `τ` in the cell fan whose interior meets the
interior of the orthant of `c₀`, the smooth star subdivision refines each fan containing a copy
`σ` of `τ` (supported on the face orthant and restricting to `τ`) by star-subdividing along
`σ`, and leaves every other fan unchanged. When `τ` is itself a ray, `starSubdivisionAlong`
along that ray is the identity, so every fan is unchanged.

This is the one statement of the condition: `ConeComplex.Subdivision.IsSmoothStarSubdivision`
asks for some `(c₀, τ)` satisfying it.
-/

public section

namespace HodgeAtoms

universe u

/-- `Δ'` is the smooth star subdivision of `Δ` at the chosen `(c₀, τ)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_at"]
def ConeComplex.Subdivision.IsSmoothStarSubdivisionAt {K : ConeComplex.{u}}
    (Δ' Δ : K.Subdivision) (hΔ : ∀ c, (Δ.fan c).IsRegular)
    (c₀ : K.Cell) (τ : PointedCone ℝ (K.rays c₀ → ℝ))
    (_hτ : τ ∈ (Δ.fan c₀).cones) (_hτ_ne : τ ≠ ⊥)
    (_hτ_pos : ∃ v ∈ τ, ∀ r, 0 < v r) : Prop :=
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
      Δ'.fan c = Δ.fan c)

end HodgeAtoms
