module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Ample

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- An invertible sheaf `L` on a scheme `X` is ample when its class in the Picard group is ample
in the sense of Tau Ceti (`LineBundleClass.IsAmple`, EGA II 4.5.3): `X` is quasi-compact and every
point lies in an affine nonvanishing locus of a global section of a positive tensor power of `L`.
On a projective scheme over a field this is the closed-immersion form of Hartshorne II.7
(bridge lemma `HodgeAtoms.isAmple_iff_exists_closedImmersion`). -/
@[blueprint "def.geometry.ample_invertible_sheaf"]
def IsAmple (X : Scheme.{u}) (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X) : Prop :=
  (TauCeti.AlgebraicGeometry.LineBundleClass.mk L).IsAmple

end HodgeAtoms
