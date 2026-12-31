module

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at
import all HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square

public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v u₁ v₁

variable {B : Type u} [Category.{v} B]
  {F G H Y : Pseudofunctor (LocallyDiscrete Bᵒᵖ) Cat.{v₁, u₁}}
  {f : F ⟶ G} {g : H ⟶ G} {k : Y ⟶ F} {p : Y ⟶ H}

/-- Package a `TwoCartesianSquare f g` together with identifications of its apex and projections. -/
def TwoCartesianSquareAt.mk (Q : TwoCartesianSquare f g) (hapex : Q.apex = Y)
    (hfst : HEq Q.fst k) (hsnd : HEq Q.snd p) : TwoCartesianSquareAt f g k p :=
  ⟨Q, hapex, hfst, hsnd⟩

/-- The underlying `TwoCartesianSquare f g` of a `TwoCartesianSquareAt f g k p`. -/
def TwoCartesianSquareAt.square (sq : TwoCartesianSquareAt f g k p) : TwoCartesianSquare f g :=
  sq.1

/-- The apex of the underlying 2-cartesian square equals `Y`. -/
theorem TwoCartesianSquareAt.apex_eq (sq : TwoCartesianSquareAt f g k p) :
    sq.square.apex = Y :=
  sq.2.1

/-- The first projection of the underlying 2-cartesian square is heterogeneously equal to `k`. -/
theorem TwoCartesianSquareAt.fst_heq (sq : TwoCartesianSquareAt f g k p) :
    HEq sq.square.fst k :=
  sq.2.2.1

/-- The second projection of the underlying 2-cartesian square is heterogeneously equal to `p`. -/
theorem TwoCartesianSquareAt.snd_heq (sq : TwoCartesianSquareAt f g k p) :
    HEq sq.square.snd p :=
  sq.2.2.2

/-- The commutativity 2-cell `k ≫ f ≅ p ≫ g` of a `TwoCartesianSquareAt f g k p`. -/
def TwoCartesianSquareAt.comm (sq : TwoCartesianSquareAt f g k p) : k ≫ f ≅ p ≫ g := by
  rcases sq with ⟨Q, h, hk, hp⟩
  subst h
  cases eq_of_heq hk
  cases eq_of_heq hp
  exact Q.comm

/-- On the nose (all identifications reflexive), the commutativity 2-cell of the
packaged square is the commutativity 2-cell of the underlying square. -/
theorem TwoCartesianSquareAt.comm_mk_self (Q : TwoCartesianSquare f g)
    (e1 : Q.apex = Q.apex) (e2 : HEq Q.fst Q.fst) (e3 : HEq Q.snd Q.snd) :
    (TwoCartesianSquareAt.mk Q e1 e2 e3).comm = Q.comm := by
  have h : TwoCartesianSquareAt.mk Q e1 e2 e3 = ⟨Q, rfl, HEq.rfl, HEq.rfl⟩ := rfl
  rw [h]
  exact rfl

/-- Packaging a square at its own apex and projections, then extracting the package,
returns the original package. -/
theorem TwoCartesianSquareAt.mk_eq (sq : TwoCartesianSquareAt f g k p) :
    TwoCartesianSquareAt.mk sq.square sq.apex_eq sq.fst_heq sq.snd_heq = sq := by
  rcases sq with ⟨Q, hapex, hfst, hsnd⟩
  rfl

end HodgeAtoms.Stack
