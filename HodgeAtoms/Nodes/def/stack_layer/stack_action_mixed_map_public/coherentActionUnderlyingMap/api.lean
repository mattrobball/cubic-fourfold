module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open CategoryTheory.Pseudofunctor
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- The morphism underlying an equivariant map is the slice extension of its restriction to
identity labels. -/
@[blueprint "HodgeAtoms.Stack.coherentActionUnderlyingMap_eq"]
theorem coherentActionUnderlyingMap_eq {S : Scheme.{u}} (G : Grp (Over S))
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (Y : FppfSliceStack S) (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action) :
    coherentActionUnderlyingMap G X A Y D f =
      StackOver.ofSliceMap X.property.1 Y.property.1 X.property.2 Y.property.2
        (A.restrict ▸ D.restrict ▸
          (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft f) := by
  rfl

/-- The underlying morphism `coherentActionUnderlyingMap` of an equivariant map of coherent
actions admits a vertical natural isomorphism comparing its functor on contravariant
Grothendieck constructions with the restriction of the equivariant map to identity labels. -/
theorem coherentActionUnderlyingMap_comparison_exists {S : Scheme.{u}} (G : Grp (Over S))
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (Y : FppfSliceStack S) (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action) :
    ∃ e : CoGrothendieck.map (coherentActionUnderlyingMap G X A Y D f).left ⋙
        sliceExtensionTotalComparison Y.val ≅
      sliceExtensionTotalComparison X.val ⋙
        CoGrothendieck.map (show X.val ⟶ Y.val from A.restrict ▸ D.restrict ▸
          (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft f),
      ∀ z, (CoGrothendieck.forget Y.val).IsHomLift
        (𝟙 ((sliceExtensionTotalComparison X.val).obj z).base) (e.hom.app z) := by
  let J := (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor
  let f' : X.val ⟶ Y.val := A.restrict ▸ D.restrict ▸ J.whiskerLeft f
  exact StackOver.ofSliceMap_comparison X.property.1 Y.property.1
    X.property.2 Y.property.2 f'

/-- The canonical vertical comparison isomorphism witnessing that `coherentActionUnderlyingMap`
extends the identity-label restriction of an equivariant map of coherent actions. -/
def coherentActionUnderlyingMapComparison {S : Scheme.{u}} (G : Grp (Over S))
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (Y : FppfSliceStack S) (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action) :
    CoGrothendieck.map (coherentActionUnderlyingMap G X A Y D f).left ⋙
      sliceExtensionTotalComparison Y.val ≅
    sliceExtensionTotalComparison X.val ⋙
      CoGrothendieck.map (show X.val ⟶ Y.val from A.restrict ▸ D.restrict ▸
        (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft f) :=
  let J := (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor
  let f' : X.val ⟶ Y.val := A.restrict ▸ D.restrict ▸ J.whiskerLeft f
  StackOver.ofSliceMapComparison X.property.1 Y.property.1 X.property.2 Y.property.2 f'

/-- Every component of `coherentActionUnderlyingMapComparison` lifts the identity morphism on
the base scheme over `S`. -/
theorem coherentActionUnderlyingMapComparison_vertical {S : Scheme.{u}} (G : Grp (Over S))
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (Y : FppfSliceStack S) (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action) :
    ∀ z, (CoGrothendieck.forget Y.val).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison X.val).obj z).base)
      ((coherentActionUnderlyingMapComparison G X A Y D f).hom.app z) :=
  let J := (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor
  let f' : X.val ⟶ Y.val := A.restrict ▸ D.restrict ▸ J.whiskerLeft f
  StackOver.ofSliceMapComparison_vertical X.property.1 Y.property.1 X.property.2 Y.property.2 f'

end HodgeAtoms.Stack
