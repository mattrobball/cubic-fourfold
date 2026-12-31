module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.one_star_step
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.rational_star_subdivision
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.one_star_step

/-!
# API for one rational star subdivision step

The unfolding equation of `ConeComplex.Cobordism.IsOneStarStep`.
-/

public section

namespace HodgeAtoms

universe u

namespace ConeComplex.Cobordism

/-- The unfolding equation of one rational star subdivision step. -/
theorem isOneStarStep_iff {K : ConeComplex.{u}} {B C : K.Cobordism} :
    B.IsOneStarStep C ↔
      ∃ (c₀ : K.Cell) (δ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ))
        (v : (K.rays c₀ → ℝ) × ℝ),
        B.IsRationalStarSubdivisionAt (fun c => C.fan c) c₀ δ v ∧
        δ ∈ (B.fan c₀).cones ∧
        v ∈ δ ∧
        (∀ τ : PointedCone ℝ ((K.rays c₀ → ℝ) × ℝ), τ.IsFaceOf δ → τ ≠ δ → v ∉ τ) ∧
        v ≠ 0 ∧
        δ ∉ fanBoundaryCones (B.fan c₀) (0, -1) ∧
        δ ∉ fanBoundaryCones (B.fan c₀) (0, 1) := by
  rfl

end ConeComplex.Cobordism

end HodgeAtoms
