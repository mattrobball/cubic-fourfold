module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.base_hom_property
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.MorphismProperty.Representable

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- A morphism `q : F ⟶ h_T` from a presheaf of sets on all schemes to the representable presheaf
of a scheme `T` is separated when its diagonal `F ⟶ F ×_{h_T} F` is a closed immersion in the
sense of representable morphisms of presheaves: it is representable by schemes and each of its
base changes along a morphism from a representable presheaf is a closed immersion of schemes. -/
@[blueprint "def.stack_layer.separated_space_hom"]
def IsSeparatedHom : BaseHomProperty.{u} := fun _ _ q =>
  MorphismProperty.presheaf @IsClosedImmersion (Limits.pullback.diagonal q)

end HodgeAtoms.Stack
