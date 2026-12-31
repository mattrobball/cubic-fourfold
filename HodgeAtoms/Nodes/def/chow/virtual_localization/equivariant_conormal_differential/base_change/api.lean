module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change

public section

open CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

/-- Extract the square and its identifications from a 2-Cartesian square with a specified cell. -/
theorem IsTwoCartesianWithCell.exists_square {F X F' X' : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {f : StackInGroupoids.Hom X' X}
    {g : StackInGroupoids.Hom F' F} {i' : StackInGroupoids.Hom F' X'}
    {c : @CategoryTheory.Iso (F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (g.vcomp i) (i'.vcomp f)}
    (h : IsTwoCartesianWithCell i f g i' c) :
    ∃ sq : TwoCartesianSquare i f,
      sq.apex = F'.toSchPseudofunctor ∧ HEq sq.fst g ∧ HEq sq.snd i' ∧ HEq sq.comm c := by
  simpa only [IsTwoCartesianWithCell] using h

/-- Construct `IsTwoCartesianWithCell` from a `TwoCartesianSquare` whose apex, projections, and
2-cell agree with the given ones. -/
theorem IsTwoCartesianWithCell.of_square {F X F' X' : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {f : StackInGroupoids.Hom X' X}
    {g : StackInGroupoids.Hom F' F} {i' : StackInGroupoids.Hom F' X'}
    {c : @CategoryTheory.Iso (F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (g.vcomp i) (i'.vcomp f)}
    (sq : TwoCartesianSquare i f)
    (hapex : sq.apex = F'.toSchPseudofunctor)
    (hfst : HEq sq.fst g) (hsnd : HEq sq.snd i') (hcomm : HEq sq.comm c) :
    IsTwoCartesianWithCell i f g i' c := by
  exact ⟨sq, hapex, hfst, hsnd, hcomm⟩

end HodgeAtoms
