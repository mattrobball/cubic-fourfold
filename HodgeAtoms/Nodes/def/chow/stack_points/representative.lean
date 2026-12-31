module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_field_point

/-! # Representatives for points of a stack -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.StackPoints

universe u

/-- Two field-valued objects agree if their pullbacks to a common field are isomorphic. -/
def Rel {X : StackInGroupoids.{u}} (a b : StackFieldPoint X.toSchPseudofunctor) : Prop :=
  ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
    Nonempty ((X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x ≅
      (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x)

end HodgeAtoms.Stack.StackPoints
