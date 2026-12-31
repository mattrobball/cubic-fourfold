module

public import HodgeAtoms.Nodes.«def».chow.stack_points.representative
import all HodgeAtoms.Nodes.«def».chow.stack_points.representative

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.StackPoints

universe u

/-- Two representatives are related exactly when their pullbacks along maps from a common
field spectrum are isomorphic. -/
theorem rel_iff {X : StackInGroupoids.{u}}
    {a b : StackFieldPoint X.toSchPseudofunctor} :
    Rel a b ↔
      ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
        Nonempty ((X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x ≅
          (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x) :=
  Iff.rfl

end HodgeAtoms.Stack.StackPoints
