module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_chow_group.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The specified projections and 2-cell exhibit the square as a 2-pullback
over an arbitrary base scheme. -/
def IsObstructionBaseChangeSquare.{u}
    {S : Scheme.{u}}
    {X X' B B' : StackOver S}
    (p : StackOver.Hom X B) (p' : StackOver.Hom X' B')
    (g : StackOver.Hom X' X) (f : StackOver.Hom B' B)
    (e : (g.left ≫ p.left : X'.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
      p'.left ≫ f.left) : Prop :=
  ∃ sq : TwoCartesianSquare p.left f.left,
    sq.apex = X'.X.toSchPseudofunctor ∧ HEq sq.fst g.left ∧ HEq sq.snd p'.left ∧ HEq sq.comm e




end HodgeAtoms.Stack
