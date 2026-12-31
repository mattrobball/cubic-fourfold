module

public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import all HodgeAtoms.Nodes.«def».chow.stack_closed_immersion

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A closed immersion has a representing pullback over every scheme test, whose projection
to the test scheme is representable by closed immersions of schemes. -/
theorem IsClosedImmersion.exists_spaceRep {X Y : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom X Y} (hi : IsClosedImmersion i)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y) :
    ∃ R : SpaceRep i t, MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion R.toBase := by
  unfold IsClosedImmersion at hi
  exact hi.2.2 T t

/-- The representation data in the definition of a stack closed immersion. -/
theorem isClosedImmersion_iff_isRepresentableWith {X Y : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom X Y) :
    IsClosedImmersion i ↔
      IsRepresentableWith
        (fun {_} {_} q => MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion q) i :=
  Iff.rfl

end HodgeAtoms.Stack
