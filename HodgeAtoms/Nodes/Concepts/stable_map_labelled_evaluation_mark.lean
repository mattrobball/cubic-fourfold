module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.ofModObj
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api.markedMapPull_ev_fst
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act.api
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj

namespace HodgeAtoms

universe u

variable {S Y U : Scheme.{u}} {sY : Y ⟶ S} {sU : U ⟶ S}

/-- The evaluation at marking `i` of a marked map over `U`, as a morphism `U ⟶ Y`
over `S`. -/
def markedMapMark (n : ℕ) (i : Fin n) (X : MarkedMapObject sY sU n) :
    Over.mk sU ⟶ Over.mk sY :=
  Over.homMk (X.of.obj.curve.marking i ≫ X.of.obj.map ≫ pullback.fst sY sU) (by
    show (X.of.obj.curve.marking i ≫ X.of.obj.map ≫ pullback.fst sY sU) ≫ sY = sU
    rw [Category.assoc, Category.assoc, pullback.condition,
      ← Category.assoc X.of.obj.map, X.of.obj.w,
      ← Category.assoc, X.of.obj.curve.marking_comp_toBase, Category.id_comp])

/-- The evaluation at a marking is constant along isomorphisms of marked maps. -/
theorem markedMapMark_eq_of_hom (n : ℕ) (i : Fin n) {X X' : MarkedMapObject sY sU n}
    (φ : X ⟶ X') : markedMapMark n i X = markedMapMark n i X' := by
  apply Over.OverMorphism.ext
  show (X.of.obj.curve.marking i ≫ X.of.obj.map ≫ pullback.fst sY sU) =
    (X'.of.obj.curve.marking i ≫ X'.of.obj.map ≫ pullback.fst sY sU)
  simp only [← Category.assoc, PrestableMap.marking_comp_map,
    PrestableMap.ev_eq_of_hom φ.iso.hom.hom i]

/-- The evaluation at a marking of a pulled-back marked map is the pullback of the
original evaluation. -/
theorem markedMapMark_pull (n : ℕ) (i : Fin n) {A B : Over S} (a : B ⟶ A)
    (X : MarkedMapObject sY A.hom n) :
    markedMapMark n i ((markedMapPull sY n a).obj X) = a ≫ markedMapMark n i X := by
  apply Over.OverMorphism.ext
  show (((markedMapPull sY n a).obj X).of.obj.curve.marking i ≫
      ((markedMapPull sY n a).obj X).of.obj.map ≫ pullback.fst sY B.hom) =
    (a.left ≫ (X.of.obj.curve.marking i ≫ X.of.obj.map ≫ pullback.fst sY A.hom))
  have h := markedMapPull_ev_fst sY n a X i
  simp only [← Category.assoc, PrestableMap.marking_comp_map] at h ⊢
  exact h

/-- Evaluation at a marking for the postcomposition action of a group scheme acting
on the target is the action on the evaluation. -/
theorem markedMapMark_postcompAct {S : Scheme.{u}} (T : Grp (Over S)) (Y : Over S)
    [ModObj T.X Y] (n : ℕ) (U : Over S) (g : (yonedaGrp.obj T).obj (op U))
    (X : MarkedMapObject Y.hom U.hom n) (i : Fin n) :
    markedMapMark n i
        ((markedMapPostcompAct (TargetPresheafAction.ofModObj T Y) n U g).obj X) =
      (show U ⟶ T.X from g) • (show U ⟶ Y from markedMapMark n i X) := by
  apply Over.OverMorphism.ext
  have hobj : ((markedMapPostcompAct (TargetPresheafAction.ofModObj T Y) n U g).obj X).of.obj =
      (PrestableMap.postcompFunctor
        ((TargetPresheafAction.ofModObj T Y).act U g).hom
        ((TargetPresheafAction.ofModObj T Y).act_snd U g)).obj X.of.obj := rfl
  show (((markedMapPostcompAct (TargetPresheafAction.ofModObj T Y) n U g).obj X).of.obj.curve.marking i ≫
      ((markedMapPostcompAct (TargetPresheafAction.ofModObj T Y) n U g).obj X).of.obj.map ≫
        pullback.fst Y.hom U.hom) =
    (((show U ⟶ T.X from g) • (show U ⟶ Y from markedMapMark n i X)).left)
  rw [hobj]
  exact modObj_postcomp_eval_target T Y n U g X.of.obj i

/-- The degree-`β` evaluation over `U` is the evaluation at the marking of the
underlying marked map. -/
theorem degreeEvaluationOver_eq_markedMapMark (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (U : Over (Spec (CommRingCat.of ℂ))) (i : Fin n) :
    letI := degreeStableMapProperty_isClosed Y n β
    ∀ (x : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op U⟩),
      degreeEvaluationOver Y n β U i x = markedMapMark n i x.obj := by
  letI := degreeStableMapProperty_isClosed Y n β
  intro x
  have heval : ∀ (ζ : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op U⟩),
      (ULift.down (((evaluationMorphisms Y n β i).app ⟨op U⟩).toFunctor.obj
        (ζ : ((degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})).obj ⟨op U⟩))).as =
        ζ.obj.of.obj.curve.marking i ≫ ζ.obj.of.obj.map ≫ pullback.fst Y.structureMap U.hom := by
    intro ζ
    let t := ((universalSections Y n β i).app ⟨op U⟩).toFunctor.obj
      (ζ : ((degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})).obj ⟨op U⟩)
    change yoneda.preimage (t.snd.val.section_.hom ≫ t.iso.inv.hom.iso.hom.1.left.hom) ≫
        t.fst.obj.of.obj.map ≫ pullback.fst Y.structureMap U.hom = _
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pullback.fst Y.structureMap U.hom)
        (universalSections_eval_section Y n β i U ζ)).trans (Category.assoc _ _ _))
  apply Over.OverMorphism.ext
  exact (degreeEvaluationOver_left_eq_eval Y n β U i x).trans (heval x)

end HodgeAtoms
