module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v u₁ v₁

/-- A 2-cartesian square over `f : F ⟶ G` and `g : H ⟶ G` whose apex and projections are
identified with `Y`, `k : Y ⟶ F`, and `p : Y ⟶ H`. -/
@[blueprint "two_cartesian_square_at"]
def TwoCartesianSquareAt {B : Type u} [Category.{v} B]
    {F G H Y : Pseudofunctor (LocallyDiscrete Bᵒᵖ) Cat.{v₁, u₁}}
    (f : F ⟶ G) (g : H ⟶ G) (k : Y ⟶ F) (p : Y ⟶ H) :=
  Subtype (fun Q : TwoCartesianSquare f g =>
    Q.apex = Y ∧ HEq Q.fst k ∧ HEq Q.snd p)

end HodgeAtoms.Stack
