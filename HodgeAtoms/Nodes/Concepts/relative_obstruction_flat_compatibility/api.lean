module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_flat_compatibility
import all HodgeAtoms.Nodes.Concepts.relative_obstruction_flat_compatibility

public section

set_option autoImplicit false

open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Unfolding equation for `pieceSquareCell`. -/
theorem pieceSquareCell_eq
    {M M' P P' B C : StackInGroupoids.{u}}
    (p : M.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (d : M'.toSchPseudofunctor ⟶ C.toSchPseudofunctor)
    (g : M'.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (j : P.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (j' : P'.toSchPseudofunctor ⟶ M'.toSchPseudofunctor)
    (u : P'.toSchPseudofunctor ⟶ P.toSchPseudofunctor)
    (π : C.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (e : (g ≫ p : M'.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ d ≫ π)
    (δ : (u ≫ j : P'.toSchPseudofunctor ⟶ M.toSchPseudofunctor) ≅ j' ≫ g) :
    pieceSquareCell p d g j j' u π e δ =
      (α_ u j p).symm ≪≫
        Bicategory.whiskerRightIso δ p ≪≫
        α_ j' g p ≪≫
        Bicategory.whiskerLeftIso j' e ≪≫
        (α_ j' d π).symm := by
  rfl

end HodgeAtoms.Stack
