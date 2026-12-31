module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_points
public import Mathlib.AlgebraicGeometry.ResidueField

/-! # The points of a stack given by an object over a scheme

For a stack in groupoids `X`, a scheme `T` and an object `x` of the fibre `X(T)`, the map
`|T| → |X|` sending a point `t` of `T` to the class of `(Spec κ(t), x|_{Spec κ(t)})`
(Stacks Project, tag 04XL, the map `|T| → |X|` of a morphism `T → X`, written on objects of the
fibre category).
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For an object `x` of the fibre `X(T)` of a stack in groupoids `X` over a scheme `T`, the map
`T → |X|` sending a point `t` of `T` to the class of `(Spec κ(t), c_t^* x)`, where
`c_t : Spec κ(t) ⟶ T` is the canonical morphism. -/
@[blueprint "def.chow.stack_point_of_object"]
noncomputable def StackPoints.ofObj {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    (x : X.toSchPseudofunctor.obj (.mk (op T))) (t : T) : StackPoints X :=
  Quot.mk _ ⟨Spec (T.residueField t), ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩,
    (X.toSchPseudofunctor.map (T.fromSpecResidueField t).op.toLoc).toFunctor.obj x⟩

end HodgeAtoms.Stack
