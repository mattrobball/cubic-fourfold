module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Convex.Cone.Simplicial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_public.heightLattice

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

/-- The cones `σ` of a fan having a point `p` in the relative interior of `σ` (in `σ` and in no
proper face of `σ`) such that `p + ε • u` lies outside the support for all small `ε > 0`. -/
def fanBoundaryCones {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
    (Φ : Fan i) (u : V) : Set (PointedCone ℝ V) :=
  {σ | σ ∈ Φ.cones ∧ ∃ p ∈ σ, (∀ τ : PointedCone ℝ V, τ.IsFaceOf σ → τ ≠ σ → p ∉ τ) ∧
    ∀ᶠ ε : ℝ in 𝓝[>] 0, p + ε • u ∉ Φ.support}


/-- A simplicial polyhedral cobordism over a regular cone complex. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism"]
structure ConeComplex.Cobordism (K : ConeComplex.{u}) where
  /-- The fan over each cell. -/
  fan : ∀ c : K.Cell, Fan (K.heightLattice c)
  /-- Every cone is simplicial. -/
  isSimplicial : ∀ c, ∀ σ ∈ (fan c).cones, σ.IsSimplicial
  /-- The support projects onto the positive orthant. -/
  image_support : ∀ c, Prod.fst '' (fan c).support =
    (PointedCone.positive ℝ (K.rays c → ℝ) : Set _)
  /-- Each fiber of the support over the orthant is a closed bounded segment. -/
  fiber_segment : ∀ c, ∀ v : K.rays c → ℝ, 0 ≤ v →
    ∃ a b : ℝ, a ≤ b ∧ {t : ℝ | (v, t) ∈ (fan c).support} = Set.Icc a b
  /-- On a face `d` of `c`, the cones of the fan of `c` over the face orthant are the cones of the
  fan of `d`, transported by restriction of coordinates. -/
  face_compat : ∀ (c d : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c →
    (fan d).cones =
      (fun σ => σ.map ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id)) ''
        {σ | σ ∈ (fan c).cones ∧ ∀ v ∈ σ, ∀ r : K.rays c, r.1 ∉ K.rays d → v.1 r = 0}
  /-- The lower boundary cones are closed under passing to faces. -/
  lower_mem_of_isFaceOf : ∀ c, ∀ σ ∈ fanBoundaryCones (fan c) (0, -1), ∀ τ, τ.IsFaceOf σ →
    τ ∈ fanBoundaryCones (fan c) (0, -1)
  /-- The upper boundary cones are closed under passing to faces. -/
  upper_mem_of_isFaceOf : ∀ c, ∀ σ ∈ fanBoundaryCones (fan c) (0, 1), ∀ τ, τ.IsFaceOf σ →
    τ ∈ fanBoundaryCones (fan c) (0, 1)
  /-- The projected lower boundary, a subdivision of `K`. -/
  lower : K.Subdivision
  /-- The cones of the projected lower boundary are the projections of the lower boundary cones. -/
  lower_cones : ∀ c, (lower.fan c).cones =
    (fun σ => σ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) '' fanBoundaryCones (fan c) (0, -1)
  /-- The projected upper boundary, a subdivision of `K`. -/
  upper : K.Subdivision
  /-- The cones of the projected upper boundary are the projections of the upper boundary cones. -/
  upper_cones : ∀ c, (upper.fan c).cones =
    (fun σ => σ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) '' fanBoundaryCones (fan c) (0, 1)



namespace ConeComplex.Cobordism





end ConeComplex.Cobordism

end HodgeAtoms
