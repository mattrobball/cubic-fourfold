module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Action.Basic
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act.api
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapAct
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.evaluation_morphisms
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory MonObj
open CategoricalPullback

namespace HodgeAtoms

universe u r v




/-- Evaluation equivariance for `evaluationMorphisms Y n β i` under the split-torus
postcomposition action. -/
theorem degreeStableMapAct_evaluation_equivariant (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (U : Over (Spec (.of ℂ))) (g : (yonedaGrp.obj T).obj (op U)) (i : Fin n)
    (ξ : letI := degreeStableMapProperty_isClosed Y n β
      ((degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})).obj ⟨op U⟩) :
    letI := degreeStableMapProperty_isClosed Y n β
    let ξ₀ : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op U⟩ := ξ
    let evF : U ⟶ Y.over :=
      Over.homMk (ULift.down (((evaluationMorphisms Y n β i).app ⟨op U⟩).toFunctor.obj ξ)).as (by
        have heq :
            (ULift.down (((evaluationMorphisms Y n β i).app ⟨op U⟩).toFunctor.obj ξ)).as =
              ξ₀.obj.of.obj.curve.marking i ≫
                ξ₀.obj.of.obj.map ≫ pullback.fst Y.structureMap U.hom := by
          let t := ((universalSections Y n β i).app ⟨op U⟩).toFunctor.obj ξ
          change yoneda.preimage (t.snd.val.section_.hom ≫ t.iso.inv.hom.iso.hom.1.left.hom) ≫
              t.fst.obj.of.obj.map ≫ pullback.fst Y.structureMap U.hom = _
          exact (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ pullback.fst Y.structureMap U.hom)
              (universalSections_eval_section Y n β i U ξ)).trans (Category.assoc _ _ _))
        rw [heq, Category.assoc, Category.assoc,
          show Y.over.hom = Y.structureMap from rfl, pullback.condition,
          ← Category.assoc ξ₀.obj.of.obj.map, ξ₀.obj.of.obj.w,
          ← Category.assoc, ξ₀.obj.of.obj.curve.marking_comp_toBase, Category.id_comp])
    let g' : U ⟶ T.X := g
    let gξ : ((degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})).obj ⟨op U⟩ :=
      (degreeStableMapAct Y T hT n β U g).obj ξ₀
    (ULift.down (((evaluationMorphisms Y n β i).app ⟨op U⟩).toFunctor.obj gξ)).as =
      (g' • evF).left := by
  let _ := degreeStableMapProperty_isClosed Y n β
  intro ξ₀ evF g' gξ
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
  rw [heval ((degreeStableMapAct Y T hT n β U g).obj ξ₀)]
  have hevF : evF = Over.homMk
      (ξ₀.obj.of.obj.curve.marking i ≫ ξ₀.obj.of.obj.map ≫ pullback.fst Y.structureMap U.hom) (by
        rw [Category.assoc, Category.assoc,
          show Y.over.hom = Y.structureMap from rfl, pullback.condition,
          ← Category.assoc ξ₀.obj.of.obj.map, ξ₀.obj.of.obj.w,
          ← Category.assoc, ξ₀.obj.of.obj.curve.marking_comp_toBase, Category.id_comp]) := by
    apply Over.OverMorphism.ext
    exact heval ξ₀
  rw [hevF]
  exact modObj_postcomp_eval_target T Y.over n U g ξ₀.obj.of.obj i



/- Scheme-slice specialization of `GroupPresheafSliceAction` to the group presheaf of points. -/



















end HodgeAtoms
