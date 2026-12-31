module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Convex.Cone.Simplicial
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import TauCeti.Algebra.Module.Primitive.Basic
public import TauCeti.Geometry.Toric.Algebraic.Ray.Basic
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.LinearAlgebra.Complex.Module

/-!
# Codefinite faces, midrays and parallelepiped points

Let `B` be a simplicial cobordism over a regular cone complex `K` and
`η = ⟨ρ₁, …, ρₘ⟩` a `π`-dependent simplicial cone of `B` containing exactly one
circuit, with `vᵢ` the primitive lattice vector on `π(ρᵢ)`. Then, up to a
positive scalar, there is a unique nontrivial linear relation `Σ rᵢ vᵢ = 0`
(`rᵢ = 0` for the rays outside the circuit), normalised so that
`Σ rᵢ wᵢ > 0` where `(vᵢ, wᵢ) ∈ ρᵢ`. A `π`-independent face `τ` of `η` is
codefinite with respect to `η` if its generators do not include both a ray with
`rᵢ > 0` and a ray with `rⱼ < 0`; rays with `rᵢ = 0` are allowed on either side
(Abramovich, Matsuki, Rashid, Definition 5.3).

The midray `Mid(τ, l)` and the parallelepiped points `par(π(γ))` of Notation 5.4
are given below; in the first the level `n` is, in use, the primitive vector `n(l)`.
-/

public section

namespace HodgeAtoms

open Filter Topology TauCeti.Toric

universe u

/-- The midray `Mid(τ, n)` of a cone `τ` in `E × ℝ` at the level `n` of the `E`
factor: the ray through the midpoint of the segment `τ ∩ π⁻¹(n)` (through that
point if the segment is a point), whose lower end `p` and upper end `q` are the
points of least and greatest height. In use, `n` is the primitive vector `n(l)` of
a ray `l` in `π(τ)`. -/
def midray {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : PointedCone ℝ (E × ℝ)) (n : E) : PointedCone ℝ (E × ℝ) :=
  PointedCone.hull ℝ {x | ∃ p ∈ τ, ∃ q ∈ τ, p.1 = n ∧ q.1 = n ∧
    (∀ y ∈ τ, y.1 = n → p.2 ≤ y.2 ∧ y.2 ≤ q.2) ∧ x = midpoint ℝ p q}


namespace ConeComplex.Cobordism



end ConeComplex.Cobordism

end HodgeAtoms
