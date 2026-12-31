module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision

/-!
# Projective subdivisions of a cone complex

A subdivision is projective when it admits a strictly convex support function: a function on
each orthant, compatible with the face identifications, which on each cone `σ` of the
subdivision agrees with an integral linear function `m_σ` and is strictly larger than `m_σ`
on the rest of the orthant (KKMS, Ch. I, §2 and Ch. II, §2; AKMW, Section 2.4).
-/

public section

namespace HodgeAtoms

universe u

/-- A subdivision of a cone complex is projective: it has a strictly convex, integral,
piecewise linear support function compatible with the faces. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_subdivision"]
def ConeComplex.Subdivision.IsProjective {K : ConeComplex.{u}} (Δ : K.Subdivision) : Prop :=
  ∃ ψ : ∀ c : K.Cell, (K.rays c → ℝ) → ℝ,
    (∀ (c d : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c →
      ∀ v : K.rays c → ℝ, 0 ≤ v → (∀ r : K.rays c, r.1 ∉ K.rays d → v r = 0) →
        ψ c v = ψ d (LinearMap.funLeft ℝ ℝ (Set.inclusion h) v)) ∧
    ∀ c, ∀ σ ∈ (Δ.fan c).cones, ∃ m : (K.rays c → ℝ) →ₗ[ℝ] ℝ,
      (∀ n : K.rays c → ℤ, ∃ k : ℤ, m (K.cellLattice c n) = k) ∧
      ∀ v : K.rays c → ℝ, 0 ≤ v → m v ≤ ψ c v ∧ (m v = ψ c v ↔ v ∈ σ)

end HodgeAtoms
