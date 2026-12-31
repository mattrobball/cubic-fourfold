module

public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
import all HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- Separatedness is the closed immersion condition on the diagonal. -/
theorem isSeparatedHom_iff {F : SchemePresheaf.{u}} {T : Scheme.{u}} (q : F ⟶ yoneda.obj T) :
    IsSeparatedHom q ↔ MorphismProperty.presheaf @IsClosedImmersion (pullback.diagonal q) :=
  Iff.rfl

end HodgeAtoms.Stack
