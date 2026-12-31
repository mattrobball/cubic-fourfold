module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.image_overlap
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.image_overlap

public section
open CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
universe u
namespace HodgeAtoms
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
local notation "Cell[" Y "," X ";" f "," g "]" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Construct a nodal pasting from the equality of its boundary cells. -/
theorem isNodalPasting_of_eq
    {X S Y T Z W : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S}
    {k : StackInGroupoids.Hom Y X} {g : StackInGroupoids.Hom T S}
    {q : StackInGroupoids.Hom Y T}
    {i : StackInGroupoids.Hom Z Y} {j : StackInGroupoids.Hom W T}
    {r : StackInGroupoids.Hom Z W}
    {kOuter : StackInGroupoids.Hom Z X} {gOuter : StackInGroupoids.Hom W S}
    (sq₁ : Square[Y.toSchPseudofunctor; k, q; f, g])
    (sq₂ : Square[Z.toSchPseudofunctor; i, r; q, j])
    (outer : Square[Z.toSchPseudofunctor; kOuter, r; f, gOuter])
    (curveCell : Cell[Z,X;i.vcomp k,kOuter])
    (baseCell : Cell[W,S;j.vcomp g,gOuter])
    (h : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) curveCell f ≪≫
        cartesianSquareCell outer =
      (Pseudofunctor.StrongTrans.associator i k f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i (cartesianSquareCell sq₁) ≪≫
        (Pseudofunctor.StrongTrans.associator i q g).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (cartesianSquareCell sq₂) g ≪≫
        Pseudofunctor.StrongTrans.associator r j g) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r baseCell) :
    IsNodalPasting sq₁ sq₂ outer curveCell baseCell := h
end HodgeAtoms
