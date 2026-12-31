module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A morphism of stacks in groupoids is stabilizer-preserving when it induces a bijection on
the automorphisms of every object over every scheme. -/
@[blueprint "def.stack_layer.stabilizer_preserving"]
def IsStabilizerPreserving {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y) : Prop :=
  ∀ (T : Scheme.{u}) (x : X.toSchPseudofunctor.obj (.mk (op T))),
    Function.Bijective (fun (α : x ⟶ x) =>
      (f.app (.mk (op T))).toFunctor.map α)

end HodgeAtoms.Stack
