module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_subdivision
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_subdivision

/-!
# API for `ConeComplex.Subdivision.IsProjective`
-/

public section

namespace HodgeAtoms

universe u

/-- Projectivity of a subdivision, spelled out. -/
theorem ConeComplex.Subdivision.isProjective_iff {K : ConeComplex.{u}} (Δ : K.Subdivision) :
    Δ.IsProjective ↔
      ∃ ψ : ∀ c : K.Cell, (K.rays c → ℝ) → ℝ,
        (∀ (c d : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c →
          ∀ v : K.rays c → ℝ, 0 ≤ v → (∀ r : K.rays c, r.1 ∉ K.rays d → v r = 0) →
            ψ c v = ψ d (LinearMap.funLeft ℝ ℝ (Set.inclusion h) v)) ∧
        ∀ c, ∀ σ ∈ (Δ.fan c).cones, ∃ m : (K.rays c → ℝ) →ₗ[ℝ] ℝ,
          (∀ n : K.rays c → ℤ, ∃ k : ℤ, m (K.cellLattice c n) = k) ∧
          ∀ v : K.rays c → ℝ, 0 ≤ v → m v ≤ ψ c v ∧ (m v = ψ c v ↔ v ∈ σ) :=
  Iff.rfl

end HodgeAtoms
