module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
import all HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

@[blueprint "is_stabilizer_preserving_iff"]
theorem isStabilizerPreserving_iff {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y) :
    IsStabilizerPreserving f ↔
      ∀ (T : Scheme.{u}) (x : X.toSchPseudofunctor.obj (.mk (op T))),
        Function.Bijective (fun (α : x ⟶ x) =>
          (f.app (.mk (op T))).toFunctor.map α) := Iff.rfl

end HodgeAtoms.Stack
