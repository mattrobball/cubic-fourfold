module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import TauCeti.CategoryTheory.Sites.Descent.Yoneda

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The object of a stack classified by a morphism from a scheme: the value at the identity. -/
@[expose]
def schemePointObject {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack T) X) :
    Pseudofunctor.CoGrothendieck X.toSchPseudofunctor :=
  ⟨T, (Pseudofunctor.yonedaEvaluation X.toSchPseudofunctor T).obj t⟩

end HodgeAtoms.Stack
