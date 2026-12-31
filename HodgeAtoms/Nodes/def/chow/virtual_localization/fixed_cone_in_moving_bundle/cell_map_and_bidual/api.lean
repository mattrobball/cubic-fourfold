module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.cell_map_and_bidual
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.cell_map_and_bidual

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

variable {W F Z X : StackInGroupoids.{u}}
    (pW : W.toSchPseudofunctor ⟶ F.toSchPseudofunctor)
    (f : F.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (w : W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (pZ : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (cell : pW ≫ f ≅ w ≫ pZ)

/-- The component of `stackModuleCellMap` at a test object is the map induced by the
corresponding component of the cell. -/
theorem stackModuleCellMap_val_app (D : StackFiniteLocallyFreeModule X)
    (y : (W.toSchPseudofunctor.CoGrothendieck)ᵒᵖ) :
    (stackModuleCellMap pW f w pZ cell D).val.app y =
      D.carrier.val.map (squareCellComponent pW f w pZ cell y.unop).op := by
  rfl

end HodgeAtoms
