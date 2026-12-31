module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_coherent_action_unit_cell_unique

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "OnBase" Y:max => StackOver.ofSlice (Y).val (Y).property.1 (Y).property.2

variable {S : Scheme.{u}} (G : Grp (Over S)) (F : FppfSliceStack S)

/-- The canonical unit modification for a trivial coherent action. -/
@[blueprint "trivial_coherent_action_unit_cell"]
def trivialCoherentActionUnitCell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor)
      (G := (OnBase F).X.toSchPseudofunctor))
    (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
    (coherentActionMorphism (trivialCoherentAction (yonedaGrp.obj G) F.val)).left :=
  (trivialCoherentActionUnitCellUnique G F).exists.choose

/-- The comparison at a point is the inverse pseudofunctor unit. -/
theorem trivialCoherentActionUnitCell_spec :
    let c := trivialCoherentActionUnitCell G F
    ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor.obj ⟨op V⟩),
      let inc := CoGrothendieck.ι (OnBase F).X.toSchPseudofunctor V
      let total := sliceExtensionTotalComparison F.val
      let y := total.obj (inc.obj
        (((groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).app ⟨op V⟩).toFunctor.obj z))
      HEq (total.map (inc.map ((c.hom.as.app ⟨op V⟩).toNatTrans.app z)))
        ((CoGrothendieck.ι F.val y.base).map ((F.val.mapId ⟨op y.base⟩).inv.toNatTrans.app y.fiber)) :=
  (trivialCoherentActionUnitCellUnique G F).exists.choose_spec

end HodgeAtoms.Stack
