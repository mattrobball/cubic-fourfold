module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.evaluation_morphisms
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import TauCeti.GroupTheory.Finiteness

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory MonObj

namespace HodgeAtoms

universe u r

section TopLevelPackage

open HodgeAtoms.Nodes.def.stack_layer.slice_extension



/-- The evaluation at marking `i` of a degree-`β` stable map over `U`, viewed as an `Over (Spec ℂ)`
morphism `U ⟶ Y.over`. -/
def degreeEvaluationOver (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (U : Over (Spec (.of ℂ))) (i : Fin n)
    (ξ : letI := degreeStableMapProperty_isClosed Y n β
      ((degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})).obj ⟨op U⟩) :
    U ⟶ Y.over :=
  letI := degreeStableMapProperty_isClosed Y n β
  let ξ₀ : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op U⟩ := ξ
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





end TopLevelPackage

end HodgeAtoms
