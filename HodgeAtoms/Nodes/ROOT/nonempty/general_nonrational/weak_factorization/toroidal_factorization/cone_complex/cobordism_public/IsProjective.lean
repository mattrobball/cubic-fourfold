module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Convex.Cone.Simplicial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism

/-!
# Polyhedral cobordisms over a regular cone complex

A (simplicial) cobordism over a regular cone complex `K` gives, for each cell `c`, a finite
rational simplicial fan in `(K.rays c → ℝ) × ℝ` with lattice `(K.rays c → ℤ) × ℤ`. Its support
projects onto the positive orthant of the cell with fibers closed bounded segments, the fans are
compatible with the faces of `K`, and the lower and upper boundary cones form subfans whose
projections are subdivisions of `K` (Morelli; Wlodarczyk, Definition 10.4.2).
-/

public section

namespace HodgeAtoms

open Filter Topology TauCeti.Toric

universe u






namespace ConeComplex.Cobordism

variable {K : ConeComplex.{u}} (B : K.Cobordism)



/-- A cobordism is projective: it has a strictly convex, integral, piecewise linear support
function compatible with the faces. Only the values on the support of each fan matter. -/
def IsProjective : Prop :=
  ∃ ψ : ∀ c : K.Cell, (K.rays c → ℝ) × ℝ → ℝ,
    (∀ (c d : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c →
      ∀ v ∈ (B.fan c).support, (∀ r : K.rays c, r.1 ∉ K.rays d → v.1 r = 0) →
        ψ c v = ψ d ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id v)) ∧
    ∀ c, ∀ σ ∈ (B.fan c).cones, ∃ m : (K.rays c → ℝ) × ℝ →ₗ[ℝ] ℝ,
      (∀ n : (K.rays c → ℤ) × ℤ, ∃ k : ℤ, m (K.heightLattice c n) = k) ∧
      ∀ v ∈ (B.fan c).support, m v ≤ ψ c v ∧ (m v = ψ c v ↔ v ∈ σ)

end ConeComplex.Cobordism

end HodgeAtoms
