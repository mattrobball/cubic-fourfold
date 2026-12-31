module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Set.Basic

/-!
# Cone complex data

The raw combinatorial data underlying a regular cone complex: cells, rays, the ray set of each
cell and a face relation. No laws are imposed here. The laws are
`HodgeAtoms.PreConeComplex.IsRegular`, and `HodgeAtoms.ConeComplex` bundles the data with them.
-/

public section

namespace HodgeAtoms

universe u

/-- Cone complex data: cells, rays, the ray set of each cell, and a face relation between cells.
No laws are imposed; see `PreConeComplex.IsRegular` and `ConeComplex`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pre_cone_complex"]
structure PreConeComplex : Type (u + 1) where
  /-- The cells (cones). -/
  Cell : Type u
  /-- The rays (one-dimensional cones). -/
  Ray : Type u
  /-- The rays of each cell; the cone of `c` is the positive orthant on these rays. -/
  rays : Cell → Set Ray
  /-- `faceLE d c`: the cone of `d` is the face of the cone of `c` spanned by the rays of `d`. -/
  faceLE : Cell → Cell → Prop

end HodgeAtoms
