module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_at
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision

/-!
# Smooth star subdivisions of a subdivided cone complex

Włodarczyk's definition of a star subdivision of a subdivided complex (Toroidal varieties
and the weak factorization theorem, Definition 4.11.5) transports the chosen ray from the
cell whose interior it meets to each cell containing it as a face. Here the ray is generated
by the sum of the primitive ray generators of a nonzero cone `τ` of the fan in that cell.
In each containing cell, the corresponding cone is supported on the face orthant and
restricts to `τ`. The operation there is `TauCeti.Toric.Fan.starSubdivisionAlong`.
The condition at a fixed cell and cone is `ConeComplex.Subdivision.IsSmoothStarSubdivisionAt`.
-/

public section

namespace HodgeAtoms

universe u

/-- `Δ'` is obtained from `Δ` by a smooth star subdivision along copies of a single cone
in the cell fans of the regular complex `K`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision"]
def ConeComplex.Subdivision.IsSmoothStarSubdivision {K : ConeComplex.{u}}
    (Δ' Δ : K.Subdivision) (hΔ : ∀ c, (Δ.fan c).IsRegular) : Prop :=
  ∃ (c₀ : K.Cell) (τ : PointedCone ℝ (K.rays c₀ → ℝ)) (hτ : τ ∈ (Δ.fan c₀).cones)
    (hτ_ne : τ ≠ ⊥) (hτ_pos : ∃ v ∈ τ, ∀ r, 0 < v r),
    Δ'.IsSmoothStarSubdivisionAt Δ hΔ c₀ τ hτ hτ_ne hτ_pos

end HodgeAtoms
