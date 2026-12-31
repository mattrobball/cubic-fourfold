module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.split_torus_irreducible

public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

/-- The multiplicative group over `C` is geometrically irreducible. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.equivariant_projective_completion.torus_geometrically_irreducible"]
theorem torus_geometricallyIrreducible :
    GeometricallyIrreducible (Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))).hom :=
  splitTorus_geometricallyIrreducible (Fin 1)

end HodgeAtoms
