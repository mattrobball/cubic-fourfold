module

public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
import all HodgeAtoms.Nodes.«def».chow.stack_point_of_object

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The point assigned to `t` by an object over `T` is represented by its pullback to the
residue-field spectrum of `t`. -/
@[blueprint "HodgeAtoms.Stack.StackPoints.ofObj_eq_quot_mk"]
theorem StackPoints.ofObj_eq_quot_mk {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    (x : X.toSchPseudofunctor.obj (.mk (op T))) (t : T) :
    StackPoints.ofObj x t =
      (Quot.mk _
        (⟨Spec (T.residueField t),
          ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (X.toSchPseudofunctor.map (T.fromSpecResidueField t).op.toLoc).toFunctor.obj x⟩ :
          StackFieldPoint X.toSchPseudofunctor) : StackPoints X) := by
  rfl

end HodgeAtoms.Stack
