module

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import all HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at
import all HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api

public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v u₁ v₁

variable {B : Type u} [Category.{v} B]
  {F G H : Pseudofunctor (LocallyDiscrete Bᵒᵖ) Cat.{v₁, u₁}}
  {f : F ⟶ G} {g : H ⟶ G}

/-- If the underlying square of `sq` is identified with `Q` on the nose as a
package over `Q.apex`, `Q.fst` and `Q.snd`, then `sq.comm` equals `Q.comm`. -/
theorem TwoCartesianSquareAt.comm_eq_of_square_eq
    {Q : TwoCartesianSquare f g}
    (sq : TwoCartesianSquareAt (Y := Q.apex) f g Q.fst Q.snd)
    (hQ : sq.square = Q) :
    sq.comm = Q.comm := by
  rcases sq with ⟨Q', ha, hk, hp⟩
  have hQ' : Q' = Q := by
    simpa [TwoCartesianSquareAt.square] using hQ
  subst hQ'
  change (TwoCartesianSquareAt.mk Q' ha hk hp).comm = Q'.comm
  convert TwoCartesianSquareAt.comm_mk_self Q' rfl HEq.rfl HEq.rfl


/-- The commutativity 2-cell of a packaged square is heterogeneously equal to the
commutativity 2-cell of its underlying 2-Cartesian square. -/
theorem TwoCartesianSquareAt.comm_heq (sq : TwoCartesianSquareAt f g k p) :
    HEq sq.comm sq.square.comm := by
  rcases sq with ⟨Q, hapex, hfst, hsnd⟩
  dsimp only [TwoCartesianSquareAt.square] at *
  subst hapex
  cases eq_of_heq hfst
  cases eq_of_heq hsnd
  rfl

end HodgeAtoms.Stack
