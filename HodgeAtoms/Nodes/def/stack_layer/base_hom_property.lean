module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- A property of morphisms `F ⟶ h_T` from a presheaf of sets `F` on the category of all schemes
(at universe `u`) to the representable presheaf `h_T = yoneda.obj T` of a scheme `T`: a
proposition for every such morphism. -/
@[blueprint "def.stack_layer.base_hom_property"]
abbrev BaseHomProperty : Type (u + 1) :=
  ∀ ⦃F : SchemePresheaf.{u}⦄ ⦃T : Scheme.{u}⦄, (F ⟶ yoneda.obj T) → Prop

end HodgeAtoms.Stack
