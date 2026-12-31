module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option quotPrecheck false in
local notation "OnBase" Y:max => StackOver.ofSlice (Y).val (Y).property.1 (Y).property.2

variable {S : Scheme.{u}} {G : Grp (Over S)} {Y X : FppfSliceStack S}
  (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
  (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
  (α : B.action ⟶ A.action) (i : StackOver.Hom (OnBase Y) (OnBase X))

variable (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X.val ≅
    sliceExtensionTotalComparison Y.val ⋙ CoGrothendieck.map (show Y.val ⟶ X.val from B.restrict ▸ A.restrict ▸
  (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
  (vertical : ∀ z, (CoGrothendieck.forget X.val).IsHomLift
    (𝟙 ((sliceExtensionTotalComparison Y.val).obj z).base) (e.hom.app z))


/-- Read the comparison in the total category via the fibre inclusion. This specifies
both outer arrows, with their source c and target d, from the given comparison e and the middle
arrow from the label t. -/
@[blueprint "coherent_action_cell_components"]
def HasCoherentActionCellComponents (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (groupSchemeActionProduct G.X (OnBase Y)).X.toSchPseudofunctor)
      (G := (OnBase X).X.toSchPseudofunctor))
    ((coherentActionMorphism B).left.vcomp i.left)
    ((groupSchemeActionProductMap G.X i).left.vcomp (coherentActionMorphism A).left)) : Prop :=
  ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct G.X (OnBase Y)).X.toSchPseudofunctor.obj ⟨op V⟩),
    let pr := groupSchemeActionProjectionPseudofunctor G.X (OnBase Y)
    let y := (CoGrothendieck.ι (OnBase Y).X.toSchPseudofunctor V).obj
      ((pr.app ⟨op V⟩).toFunctor.obj z)
    let ty := (CoGrothendieck.ι (OnBase Y).X.toSchPseudofunctor V).obj
      (((coherentActionMorphism B).left.app ⟨op V⟩).toFunctor.obj z)
    let zY := (sliceExtensionTotalComparison Y.val).obj y
    let t := sliceExtensionActionGroupPoint Y.property.1 Y.property.2 V z
    let q := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op zY.base)
    let β := (α.app ⟨q⟩).toFunctor
    ∃ (g : q ⟶ q) (_ : HEq g.fiber t) (_ : g.base = 𝟙 _)
      (b : B.action.obj ⟨q⟩) (_ : HEq b zY.fiber)
      (c d : A.action.obj ⟨q⟩)
      (_ : HEq c ((CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X.val).obj ty).fiber)
      (_ : HEq d ((CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X.val).obj y).fiber)
      (u : c ⟶ β.obj ((B.action.map ⟨g⟩).toFunctor.obj b))
      (v : β.obj b ⟶ d),
      let F := (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp A.action
      let lift := CoGrothendieck.ι F zY.base
      HEq (lift.map u) (e.hom.app ty) ∧
      HEq (lift.map v) (e.inv.app y) ∧
      HEq ((sliceExtensionTotalComparison X.val).map
        ((CoGrothendieck.ι (OnBase X).X.toSchPseudofunctor V).map
          ((cell.hom.as.app ⟨op V⟩).toNatTrans.app z)))
        (lift.map (u ≫ (α.naturality ⟨g⟩).hom.toNatTrans.app b ≫
          (A.action.map ⟨g⟩).toFunctor.map v))

end HodgeAtoms.Stack
