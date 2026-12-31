module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import all Mathlib.AlgebraicGeometry.Morphisms.FlatRank

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The definition of `Scheme.Hom.finrank` unfolded at a point: it is the
`RingHom.finrank` of the map of global sections of the pullback to the
affine chart containing the point, at the corresponding prime. -/
theorem finrank_eq_ringHomFinrank_affineOpenCover {U V : Scheme.{u}} (f : U ⟶ V)
    (s : V) :
    f.finrank s =
      ((Limits.pullback.snd f
          (V.affineOpenCover.f (V.affineOpenCover.idx s))).appTop.hom.finrank
        ((Spec (V.affineOpenCover.X (V.affineOpenCover.idx s))).isoSpec.hom
          (V.affineOpenCover.covers s).choose)) := by
  simp only [AlgebraicGeometry.Scheme.Hom.finrank,
    AlgebraicGeometry.IsAffine.finrank]

end HodgeAtoms.Stack
