module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_cell_components_unique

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


/-- The equivariance cell of the given map and vertical comparison. -/
@[blueprint "coherent_action_morphism_cell"]
def coherentActionMorphismCell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (groupSchemeActionProduct G.X (OnBase Y)).X.toSchPseudofunctor)
      (G := (OnBase X).X.toSchPseudofunctor))
    ((coherentActionMorphism B).left.vcomp i.left)
    ((groupSchemeActionProductMap G.X i).left.vcomp (coherentActionMorphism A).left) :=
  (coherentActionCellComponentsUnique B A α i e vertical).exists.choose

/-- Its components are obtained by conjugating the labelled naturality isomorphism. -/
theorem coherentActionMorphismCell_components :
    HasCoherentActionCellComponents B A α i e (coherentActionMorphismCell B A α i e vertical) :=
  (coherentActionCellComponentsUnique B A α i e vertical).exists.choose_spec

end HodgeAtoms.Stack
