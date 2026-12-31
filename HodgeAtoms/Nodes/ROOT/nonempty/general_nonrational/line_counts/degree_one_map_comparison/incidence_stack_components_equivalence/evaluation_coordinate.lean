module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections.api

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- For a stable-map family over `T` and a marking `j`, the `j`-th coordinate of the product
evaluation morphism equals the marking composed with the family map and the first projection. -/
theorem stableMapEvaluation_coordinate (V : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over))
    (T : Scheme.{0}) (u : (stableMapDMRealization V n β).X.toSchPseudofunctor.obj ⟨op T⟩)
    (j : Fin n) :
    let S : Over (Spec (CommRingCat.of ℂ)) := u.1.base
    let f := u.1.fiber.obj.of.obj
    let evu := pt (yoneda.obj (schemePower V.over n).left)
      (((evaluationProductMorphism V n β).left.app ⟨op T⟩).toFunctor.obj u)
    evu ≫ WidePullback.π (fun _ : Fin n => V.over.hom) j =
      eqToHom u.2.symm ≫ f.curve.marking j ≫ f.map ≫ pullback.fst V.structureMap S.hom := by
  intro S f evu
  let t := ((universalSections V n β j).app ⟨op S⟩).toFunctor.obj u.1.fiber
  let liftEv : S.left ⟶ widePullback (Spec (CommRingCat.of ℂ))
      (fun _ : Fin n => V.over.left) (fun _ : Fin n => V.over.hom) :=
    WidePullback.lift S.hom
      (fun i : Fin n =>
        (ULift.down (ULiftHom.objDown.{1, 1}
          (((evaluationMorphisms V n β i).app ⟨op S⟩).toFunctor.obj u.1.fiber))).as)
      (fun i => eval_comp_structureMap V n β S u.1.fiber i)
  have hevu_def : evu = eqToHom u.2.symm ≫ liftEv := rfl
  have h1 : evu ≫ WidePullback.π (fun _ : Fin n => V.over.hom) j =
      eqToHom u.2.symm ≫
        (ULift.down (ULiftHom.objDown.{1, 1}
          (((evaluationMorphisms V n β j).app ⟨op S⟩).toFunctor.obj u.1.fiber))).as :=
    (congrArg (· ≫ WidePullback.π (fun _ : Fin n => V.over.hom) j) hevu_def).trans
      ((Category.assoc (eqToHom u.2.symm) liftEv _).trans
        (congrArg (eqToHom u.2.symm ≫ ·) (WidePullback.lift_π _ _ _ _ j)))
  refine h1.trans (congrArg (eqToHom u.2.symm ≫ ·) ?_)
  change yoneda.preimage (t.snd.val.section_.hom ≫ t.iso.inv.hom.iso.hom.1.left.hom) ≫
      t.fst.obj.of.obj.map ≫ pullback.fst V.structureMap S.hom = _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ pullback.fst V.structureMap S.hom)
      (universalSections_eval_section V n β j S u.1.fiber)).trans (Category.assoc _ _ _))

end HodgeAtoms
