module

public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
import all HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The point of `|X|` assigned to `y` by a morphism `p : h_U ⟶ X` is also the point assigned
to `y` by the object `p(id_U)` of `X(U)`, where `id_U` is the identity object of `h_U(U)`. -/
theorem StackPoints.ofScheme_eq_ofObj {U : Scheme.{u}} {X : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) X) (y : U) :
    StackPoints.ofScheme p y =
      StackPoints.ofObj
        ((p.app (.mk (op U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) y := by
  rfl

end HodgeAtoms.Stack
