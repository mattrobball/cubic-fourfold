module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism
public import Mathlib.Geometry.Convex.Cone.Simplicial
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import TauCeti.Algebra.Module.Primitive.Basic
public import TauCeti.Geometry.Toric.Algebraic.Ray.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_public.IsPiDependent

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



namespace ConeComplex.Cobordism

variable {K : ConeComplex.{u}} (B : K.Cobordism)

/-- Fan-level codefiniteness: a `π`-independent face `τ` of a `π`-dependent
simplicial cone `η` of a fan `Φ`, which contains exactly one circuit of `Φ`
(a minimal `π`-dependent cone of `Φ`), is codefinite with respect to `η` in
`Φ` if the generators of `τ` do not include both a ray with `rᵢ > 0` and a
ray with `rⱼ < 0`, where `Σ rᵢ vᵢ = 0` is the nontrivial linear relation
among the primitive projected generators `vᵢ` of the rays of `η`, zero off
the circuit, normalised so that `Σ rᵢ wᵢ > 0` for `(vᵢ, wᵢ) ∈ ρᵢ` and unique
up to a positive scalar; rays with `rᵢ = 0` are allowed on either side. -/
def IsCodefiniteInFan (c : K.Cell) (Φ : Fan (K.heightLattice c))
    (η τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)) (hη : η ∈ Φ.cones) : Prop :=
  letI := ToricRay.finite_of_fg ((Φ.isToricCone hη).fg)
  letI := Fintype.ofFinite (ToricRay η)
  τ.IsFaceOf η ∧ ¬ IsPiDependent τ ∧ IsPiDependent η ∧ η.IsSimplicial ∧
    (∃! σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
      Minimal (fun γ => γ ∈ Φ.cones ∧ IsPiDependent γ) σ ∧ σ.IsFaceOf η) ∧
    ∃ σ : PointedCone ℝ ((K.rays c → ℝ) × ℝ),
      Minimal (fun γ => γ ∈ Φ.cones ∧ IsPiDependent γ) σ ∧ σ.IsFaceOf η ∧
      ∃ (v : ToricRay η → (K.rays c → ℤ)) (w : ToricRay η → ℝ) (r : ToricRay η → ℝ),
        (∀ i : ToricRay η, ((K.cellLattice c) (v i), w i) ∈ i.toPointedCone) ∧
        (∀ i : ToricRay η, TauCeti.IsPrimitive (v i)) ∧
        (∑ i : ToricRay η, r i • (K.cellLattice c) (v i) = 0) ∧
        (∃ i : ToricRay η, r i ≠ 0) ∧
        (0 < ∑ i : ToricRay η, r i * w i) ∧
        (∀ i : ToricRay η, ¬ i.toPointedCone ≤ σ → r i = 0) ∧
        (∀ v' : ToricRay η → (K.rays c → ℤ), ∀ w' : ToricRay η → ℝ, ∀ r' : ToricRay η → ℝ,
          (∀ i : ToricRay η, ((K.cellLattice c) (v' i), w' i) ∈ i.toPointedCone) →
          (∀ i : ToricRay η, TauCeti.IsPrimitive (v' i)) →
          (∑ i : ToricRay η, r' i • (K.cellLattice c) (v' i) = 0) →
          (∃ i : ToricRay η, r' i ≠ 0) →
          (0 < ∑ i : ToricRay η, r' i * w' i) →
          (∀ i : ToricRay η, ¬ i.toPointedCone ≤ σ → r' i = 0) →
          ∃ l : ℝ, 0 < l ∧ ∀ i : ToricRay η, r' i = l * r i) ∧
        ((∀ i : ToricRay η, i.toPointedCone ≤ τ → 0 ≤ r i) ∨
          (∀ i : ToricRay η, i.toPointedCone ≤ τ → r i ≤ 0))

/-- A `π`-independent face `τ` of a `π`-dependent simplicial cone `η` of `B`,
which contains exactly one circuit, is codefinite with respect to `η` if the
generators of `τ` do not include both a ray with `rᵢ > 0` and a ray with
`rⱼ < 0`, where `Σ rᵢ vᵢ = 0` is the nontrivial linear relation among the
primitive projected generators `vᵢ` of the rays of `η`, normalised so that
`Σ rᵢ wᵢ > 0` for `(vᵢ, wᵢ) ∈ ρᵢ` and unique up to a positive scalar; rays with
`rᵢ = 0` are allowed on either side. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.codefinite"]
def IsCodefinite (c : K.Cell) (η τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ))
    (hη : η ∈ (B.fan c).cones) : Prop :=
  IsCodefiniteInFan c (B.fan c) η τ hη

end ConeComplex.Cobordism

end HodgeAtoms
