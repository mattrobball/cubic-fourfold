module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack

/-! # The point of a stack given by a point of a scheme over it

For a scheme `U`, a morphism of stacks `p : h_U ⟶ X` and a point `y ∈ U`, the point of `|X|` given
by the residue field point `Spec κ(y) ⟶ U` followed by `p`.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For a morphism of stacks `p : h_U ⟶ X` from the stack of a scheme `U`, the map `U → |X|`
sending a point `y` of `U` to the class of `(Spec κ(y), p(y))`, where `p(y)` is the image under
`p` of the object `Spec κ(y) ⟶ U` (the canonical morphism) of the fibre of `h_U` over
`Spec κ(y)`. -/
@[blueprint "def.chow.stack_point_of_scheme"]
noncomputable def StackPoints.ofScheme {U : Scheme.{u}} {X : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) X) (y : U) : StackPoints X :=
  StackPoints.ofObj
    ((p.app (.mk (op U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) y

end HodgeAtoms.Stack
