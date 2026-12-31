module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_at

/-!
# API for smooth star subdivisions of a subdivided cone complex
-/

public section

namespace HodgeAtoms

universe u

/-- A smooth star subdivision is witnessed at a single cell and cone: the defining
existential of `ConeComplex.Subdivision.IsSmoothStarSubdivision`, unpacked. -/
theorem ConeComplex.Subdivision.isSmoothStarSubdivision_exists_at {K : ConeComplex.{u}}
    {Δ' Δ : K.Subdivision} {hΔ : ∀ c, (Δ.fan c).IsRegular}
    (h : Δ'.IsSmoothStarSubdivision Δ hΔ) :
    ∃ (c₀ : K.Cell) (τ : PointedCone ℝ (K.rays c₀ → ℝ)) (hτ : τ ∈ (Δ.fan c₀).cones)
      (hne : τ ≠ ⊥) (hpos : ∃ v ∈ τ, ∀ r, 0 < v r),
      Δ'.IsSmoothStarSubdivisionAt Δ hΔ c₀ τ hτ hne hpos :=
  h


/-- A smooth star subdivision, spelled out. -/
theorem ConeComplex.Subdivision.isSmoothStarSubdivision_iff {K : ConeComplex.{u}}
    {Δ' Δ : K.Subdivision} (hΔ : ∀ c, (Δ.fan c).IsRegular) :
    Δ'.IsSmoothStarSubdivision Δ hΔ ↔
      ∃ (c₀ : K.Cell) (τ : PointedCone ℝ (K.rays c₀ → ℝ)) (hτ : τ ∈ (Δ.fan c₀).cones)
        (hτ_ne : τ ≠ ⊥) (hτ_pos : ∃ v ∈ τ, ∀ r, 0 < v r),
        Δ'.IsSmoothStarSubdivisionAt Δ hΔ c₀ τ hτ hτ_ne hτ_pos :=
  Iff.rfl

end HodgeAtoms
