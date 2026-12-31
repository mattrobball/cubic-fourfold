module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.canonical_sheaf_invertible_over_field

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- The canonical invertible sheaf omega_Y on a scheme Y smooth of relative dimension 2
over `Spec R`, for any commutative ring `R`. The underlying module is the canonical sheaf
`omega_Y = Lambda^2 Omega^1_{Y/R}`, and its invertibility is canonicalSheaf_isInvertible. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_invertible_sheaf"]
noncomputable def canonicalInvertibleSheaf {R : Type u} [CommRing R]
    (Y : Over (Spec (CommRingCat.of R))) [SmoothOfRelativeDimension 2 Y.hom] :
    TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left :=
  ⟨HodgeAtoms.canonicalSheaf Y 2, HodgeAtoms.canonicalSheaf_isInvertible Y⟩

end HodgeAtoms
