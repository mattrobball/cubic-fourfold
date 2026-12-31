module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

namespace HodgeAtoms.Stack

/-- An étale presentation of a presheaf of sets `F` on all schemes (at universe `u`): a scheme
`U` together with a morphism `a : h_U ⟶ F` that is an étale atlas in TauCeti's sense
(representable by schemes, with étale surjective base changes along every `h_T ⟶ F`). -/
@[blueprint "def.stack_layer.etale_presentation"]
structure EtalePresentation (F : SchemePresheaf.{u}) where
  /-- The scheme of the presentation. -/
  U : Scheme.{u}
  /-- The map from the functor of points of `U` to `F`. -/
  a : yoneda.obj U ⟶ F
  /-- The map `a` is an étale atlas. -/
  isEtaleAtlas : EtaleAtlas a

end HodgeAtoms.Stack
