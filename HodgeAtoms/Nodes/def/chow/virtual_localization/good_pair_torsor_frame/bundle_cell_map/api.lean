module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.bundle_cell_map
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.bundle_cell_map
public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
/-- Evaluation of the carrier comparison at a test object. -/
theorem dmBundleCellMap_val_app {X Y : StackInGroupoids.{u}} {f g : StackInGroupoids.Hom Y X}
    (e : @Iso _ Pseudofunctor.StrongTrans.homCategory f g) (E : StackFiniteLocallyFreeModule X)
    (y : Y.toSchPseudofunctor.CoGrothendieckᵒᵖ) :
    (dmBundleCellMap e E).val.app y = E.carrier.val.map (totalModificationComponent e y.unop).hom.op :=
  by rfl
end HodgeAtoms
