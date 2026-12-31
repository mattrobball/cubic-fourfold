module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision
public import Mathlib.Geometry.Convex.Cone.Simplicial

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


/-- The lattice map `(K.rays c → ℤ) × ℤ → (K.rays c → ℝ) × ℝ` of a cell with a height
coordinate. It is the product of the lattice map of the cell and the cast of integers. -/
abbrev ConeComplex.heightLattice (K : ConeComplex.{u}) (c : K.Cell) :
    (K.rays c → ℤ) × ℤ →+ (K.rays c → ℝ) × ℝ :=
  (K.cellLattice c).prodMap (Int.castAddHom ℝ)




namespace ConeComplex.Cobordism





end ConeComplex.Cobordism

end HodgeAtoms
