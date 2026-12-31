module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import all HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.v1.two_cartesian_square_at
import all HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.v1.two_cartesian_square_at.api

public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v u₁ v₁

/-- Packaging a square at specified projections preserves the original square. -/
theorem TwoCartesianSquareAt.square_mk {B : Type u} [Category.{v} B]
    {F G H Y : Pseudofunctor (LocallyDiscrete Bᵒᵖ) Cat.{v₁, u₁}}
    {f : F ⟶ G} {g : H ⟶ G} {k : Y ⟶ F} {p : Y ⟶ H}
    (Q : TwoCartesianSquare f g) (ha : Q.apex = Y)
    (hk : HEq Q.fst k) (hp : HEq Q.snd p) :
    (TwoCartesianSquareAt.mk Q ha hk hp).square = Q := by rfl

end HodgeAtoms.Stack
