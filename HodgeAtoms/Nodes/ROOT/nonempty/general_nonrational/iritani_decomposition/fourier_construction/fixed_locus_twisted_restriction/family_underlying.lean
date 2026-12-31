module

public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api

public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
set_option backward.isDefEq.respectTransparency false

/-- The restriction of an equivariant map to identity labels has the values of the
equivariant map at the identity section. -/
theorem coherentAction_restrict_obj {S : Scheme.{u}} (G : Grp (Over S))
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) H)
    (f : A.action ⟶ D.action) (U : Over S) (q : F.obj ⟨op U⟩)
    (q' : A.action.obj ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)⟩)
    (hq : HEq q q') (y : H.obj ⟨op U⟩)
    (hy : HEq y ((f.app
      ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)⟩).toFunctor.obj q')) :
    (((A.restrict ▸ D.restrict ▸
      (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft f :
        F ⟶ H)).app ⟨op U⟩).toFunctor.obj q = y := by
  rcases A with ⟨A, hA⟩
  rcases D with ⟨D, hD⟩
  subst hA
  subst hD
  obtain rfl := eq_of_heq hq
  exact (eq_of_heq hy).symm

/-- The map underlying an equivariant map sends the slice object of `q` to the slice object
of the value of the equivariant map. -/
theorem coherentActionUnderlyingMap_inclFibre_obj {S : Scheme.{u}} (G : Grp (Over S))
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (Y : FppfSliceStack S) (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action) (Z : Scheme.{u}) (g : Z ⟶ S) (q : X.val.obj ⟨op (Over.mk g)⟩)
    (q' : A.action.obj ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op (Over.mk g))⟩)
    (hq : HEq q q') (y : Y.val.obj ⟨op (Over.mk g)⟩)
    (hy : HEq y ((f.app
      ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op (Over.mk g))⟩).toFunctor.obj q')) :
    ((coherentActionUnderlyingMap G X A Y D f).left.app ⟨op Z⟩).toFunctor.obj
        ((inclFibre (F := X.val) Z g).obj q) = (inclFibre (F := Y.val) Z g).obj y := by
  rw [coherentActionUnderlyingMap_eq]
  refine (StackOver.ofSliceMap_app_mk X.property.1 Y.property.1 X.property.2 Y.property.2
    _ g q).trans ?_
  exact congrArg (SliceExtension.mk g) (coherentAction_restrict_obj G A D f _ q q' hq y hy)

/-- Evaluating a family of a fixed component through the fixed stack agrees, up to an arrow,
with evaluating the value of its equivariant inclusion. -/
theorem fixedComponent_evaluation_hom {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) {L : StackOver (Spec (CommRingCat.of k))}
    (ev : StackOver.Hom L X.toStackOver) {c : ConnectedComponents (StackPoints L.X)}
    (I : FixedComponentLocalizationInclusion X ev c)
    {W : StackInGroupoids.{u}} (E : X.toStackOver.X.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
    (Z : Scheme.{u}) (g : Z ⟶ Spec (CommRingCat.of k)) (q : I.stack.val.obj ⟨op (Over.mk g)⟩)
    (y : X.stack.val.obj ⟨op (Over.mk g)⟩)
    (hy : HEq y ((I.equivariant.app
      ⟨(yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k
        (ULift (Fin r)))).singleObjSection.toFunctor.obj (op (Over.mk g))⟩).toFunctor.obj q)) :
    Nonempty ((E.app ⟨op Z⟩).toFunctor.obj ((inclFibre (F := X.stack.val) Z g).obj y) ⟶
      ((I.component.left.vcomp (ev.left.vcomp E)).app ⟨op Z⟩).toFunctor.obj
        ((inclFibre (F := I.stack.val) Z g).obj q)) := by
  have h := coherentActionUnderlyingMap_inclFibre_obj _ I.stack _ X.stack X.action
    I.equivariant Z g q q HEq.rfl y hy
  rw [← h]
  exact ⟨(E.app ⟨op Z⟩).toFunctor.map
    ((I.overEvaluation.hom.as.app ⟨op Z⟩).toNatTrans.app _)⟩

end HodgeAtoms
