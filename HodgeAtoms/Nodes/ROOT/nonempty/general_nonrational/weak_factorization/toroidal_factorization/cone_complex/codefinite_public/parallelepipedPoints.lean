module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Convex.Cone.Simplicial
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import TauCeti.Algebra.Module.Primitive.Basic
public import TauCeti.Geometry.Toric.Algebraic.Ray.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision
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


/-- The parallelepiped points `par(π(γ))` of a finitely generated cone `γ` over a cell
`c` of `K`: the lattice points `q` of the cell that are sums `Σ aⱼ vⱼ` with all
`0 < aⱼ < 1`, where `vⱼ` is the primitive lattice vector on the projection `π(ρⱼ)` of
the ray `ρⱼ` of `γ`. -/
def parallelepipedPoints (K : ConeComplex.{u}) (c : K.Cell)
    (γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)) (hγ : γ.FG) : Set (K.rays c → ℤ) :=
  letI := ToricRay.finite_of_fg hγ
  letI := Fintype.ofFinite (ToricRay γ)
  {q | ∃ (v : ToricRay γ → (K.rays c → ℤ)) (a : ToricRay γ → ℝ),
    (∀ j, TauCeti.IsPrimitive (v j) ∧ ∃ w : ℝ, (K.cellLattice c (v j), w) ∈ j.toPointedCone) ∧
    (∀ j, 0 < a j ∧ a j < 1) ∧ K.cellLattice c q = ∑ j, a j • K.cellLattice c (v j)}

namespace ConeComplex.Cobordism



end ConeComplex.Cobordism

end HodgeAtoms
