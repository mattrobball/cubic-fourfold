module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex
public import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision

/-!
# Subdivisions of a regular cone complex

A subdivision of a regular cone complex `K` gives, for each cell `c`, a finite rational fan
(Tau Ceti's `TauCeti.Toric.Fan`) in `K.rays c → ℝ` with
lattice `K.rays c → ℤ` whose support is the positive orthant, such that on each face `d` of `c`
the cones lying in the face orthant are exactly the cones of the fan of `d`, transported by the
coordinate identification of the face orthant.
-/

public section

namespace HodgeAtoms

universe u

/-- The lattice map `(K.rays c → ℤ) → (K.rays c → ℝ)` of a cell. -/
abbrev ConeComplex.cellLattice (K : ConeComplex.{u}) (c : K.Cell) :
    (K.rays c → ℤ) →+ (K.rays c → ℝ) :=
  (Int.castAddHom ℝ).compLeft (K.rays c)

/-- A subdivision of a regular cone complex: a compatible family of fans subdividing the orthants. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision"]
structure ConeComplex.Subdivision (K : ConeComplex.{u}) where
  /-- The fan subdividing the cone of each cell. -/
  fan : ∀ c : K.Cell, TauCeti.Toric.Fan (K.cellLattice c)
  /-- Each fan has support the positive orthant of its cell. -/
  support_eq : ∀ c, (fan c).support = (PointedCone.positive ℝ (K.rays c → ℝ) : Set _)
  /-- On a face `d` of `c`, the cones of the fan of `c` inside the face orthant are the cones of
  the fan of `d`, transported by restriction of coordinates. -/
  face_compat : ∀ (c d : K.Cell) (h : K.rays d ⊆ K.rays c), K.faceLE d c →
    (fan d).cones =
      (fun σ => σ.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h))) ''
        {σ | σ ∈ (fan c).cones ∧ ∀ v ∈ σ, ∀ r : K.rays c, r.1 ∉ K.rays d → v r = 0}

end HodgeAtoms
