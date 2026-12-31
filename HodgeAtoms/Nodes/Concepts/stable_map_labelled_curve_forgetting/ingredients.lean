module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapCoherentAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.exists_unique
public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.witness

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Stack HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- The shared ingredients of the curve-forgetting comparison: the shrink-Homs inverse functor
on each prestable-curve object, and its compatibility with components, pullbacks and the
universe transport of `markedCurveStackLiftToFamilies`. -/
theorem stableMapLabelledCurveForgetting_ingredients
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    ∃ R : ∀ T : (LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ), (prestableCurveStack n (Spec (CommRingCat.of ℂ))).obj T ⥤ ((Over.forget (Spec (CommRingCat.of ℂ))).op.toPseudofunctor.comp (markedCurveFamilies.{0} n)).obj T,
      (∀ T : (LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ), ∀ {X Y : (prestableCurveStack n (Spec (CommRingCat.of ℂ))).obj T},
        (R T).obj X = (R T).obj Y → X = Y) ∧
      (∀ T : (LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ), ∀ {X Y : (prestableCurveStack n (Spec (CommRingCat.of ℂ))).obj T} (f g : X ⟶ Y),
        (R T).map f = (R T).map g → f = g) ∧
      (∀ T : (LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ), ((markedCurveStackLiftToFamilies n (Spec (CommRingCat.of ℂ))).app T).toFunctor =
        (ULiftHom.down : ULiftHom.{1} ((prestableCurveStack n (Spec (CommRingCat.of ℂ))).obj T) ⥤ (prestableCurveStack n (Spec (CommRingCat.of ℂ))).obj T) ⋙ R T) ∧
      (∀ {T₁ T₂ : (LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ)} (g : T₁ ⟶ T₂) (z : (prestableCurveStack n (Spec (CommRingCat.of ℂ))).obj T₁),
        (((Over.forget (Spec (CommRingCat.of ℂ))).op.toPseudofunctor.comp (markedCurveFamilies.{0} n)).map g).toFunctor.obj ((R T₁).obj z) =
          (R T₂).obj (((prestableCurveStack n (Spec (CommRingCat.of ℂ))).map g).toFunctor.obj z)) ∧
      (∀ {T₁ T₂ : (LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ)} (g : T₁ ⟶ T₂) (z : (prestableCurveStack n (Spec (CommRingCat.of ℂ))).obj T₁),
        ((markedCurveStackLiftToFamilies n (Spec (CommRingCat.of ℂ))).naturality g).hom.toNatTrans.app (ULiftHom.objUp.{1, 1} z) ≍
          𝟙 ((R T₂).obj (((prestableCurveStack n (Spec (CommRingCat.of ℂ))).map g).toFunctor.obj z))) ∧
      (∀ a : (LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))),
        ((ULiftHom.down : ULiftHom.{1} ((degreeStableMapCoherentAction Y T hT n β).action.obj a) ⥤ (degreeStableMapCoherentAction Y T hT n β).action.obj a) ⋙ ((stableMapLabelledCurveForgettingWitness Y T hT n β).app a).toFunctor ⋙
          (ULiftHom.up : (prestableCurveStack n (Spec (CommRingCat.of ℂ))).obj ((Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor.obj a) ⥤ ULiftHom.{1} ((prestableCurveStack n (Spec (CommRingCat.of ℂ))).obj ((Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor.obj a))) ⋙
          ((markedCurveStackLiftToFamilies n (Spec (CommRingCat.of ℂ))).app ((Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor.obj a)).toFunctor) ≍ ((degreeForgetfulMorphism Y n β).app ((Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor.obj a)).toFunctor) ∧
      (∀ {a b : (LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)))} (f : a ⟶ b) (ξ : ((degreeStableMapCoherentAction Y T hT n β).action.comp catULift.{1}).obj a),
        (R ((Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor.obj b)).map (((stableMapLabelledCurveForgettingWitness Y T hT n β).naturality f).hom.toNatTrans.app
            (ULiftHom.objDown.{1, 1} ξ)) ≍
          ((degreeForgetfulMorphism Y n β).naturality ((Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor.map f)).hom.toNatTrans.app ξ) := by
  letI := degreeStableMapProperty_isClosed Y n β
  refine ⟨fun T => ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj ⟨(Over.forget (Spec (CommRingCat.of ℂ))).op.obj T.as⟩), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T X Y hXY
    exact (ShrinkHoms.from_to X).symm.trans
      ((congrArg ShrinkHoms.toShrinkHoms hXY).trans (ShrinkHoms.from_to Y))
  · intro T X Y f g hfg
    exact (ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj
      ⟨(Over.forget (Spec (CommRingCat.of ℂ))).op.obj T.as⟩)).map_injective hfg
  · intro T
    exact markedCurveStackLiftToFamilies_app_eq n (Spec (CommRingCat.of ℂ)) T
  · intro T₁ T₂ g z
    have hw : ((markedCurveStackLiftToFamilies n (Spec (CommRingCat.of ℂ))).app T₁).toFunctor.obj (ULiftHom.objUp.{1, 1} z) =
        ((ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj
          ⟨(Over.forget (Spec (CommRingCat.of ℂ))).op.obj T₁.as⟩)).obj z) := by
      have hWapp : ((markedCurveStackLiftToFamilies n (Spec (CommRingCat.of ℂ))).app T₁).toFunctor =
          (ULiftHom.down : ULiftHom.{1} ((prestableCurveStack n (Spec (CommRingCat.of ℂ))).obj T₁) ⥤ (prestableCurveStack n (Spec (CommRingCat.of ℂ))).obj T₁) ⋙
            ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj
              ⟨(Over.forget (Spec (CommRingCat.of ℂ))).op.obj T₁.as⟩) :=
        markedCurveStackLiftToFamilies_app_eq n (Spec (CommRingCat.of ℂ)) T₁
      have hh := Functor.congr_obj hWapp (ULiftHom.objUp.{1, 1} z)
      have hdown : (ULiftHom.down : ULiftHom.{1} ((prestableCurveStack n (Spec (CommRingCat.of ℂ))).obj T₁) ⥤ (prestableCurveStack n (Spec (CommRingCat.of ℂ))).obj T₁).obj
          (ULiftHom.objUp.{1, 1} z) = z :=
        (ULiftHom.down_obj (ULiftHom.objUp.{1, 1} z)).trans (objDown_objUp.{1, 1} z)
      have h1 : (ULiftHom.down ⋙ ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj
            ⟨(Over.forget (Spec (CommRingCat.of ℂ))).op.obj T₁.as⟩)).obj (ULiftHom.objUp.{1, 1} z) =
          (ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj
              ⟨(Over.forget (Spec (CommRingCat.of ℂ))).op.obj T₁.as⟩)).obj z :=
        (Functor.comp_obj (ULiftHom.down) _ (ULiftHom.objUp.{1, 1} z)).trans
          (congrArg (ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj
              ⟨(Over.forget (Spec (CommRingCat.of ℂ))).op.obj T₁.as⟩)).obj hdown)
      exact hh.trans h1
    have hc := markedCurveStackLiftToFamilies_codomain_eq n (Spec (CommRingCat.of ℂ)) g z
    exact (congrArg (((Over.forget (Spec (CommRingCat.of ℂ))).op.toPseudofunctor.comp (markedCurveFamilies.{0} n)).map g).toFunctor.obj hw.symm).trans hc
  · intro T₁ T₂ g z
    exact markedCurveStackLiftToFamilies_naturality_app_heq n (Spec (CommRingCat.of ℂ)) g z
  · intro a
    exact stableMapLabelledCurveForgettingWitness_app_toFunctor Y T hT n β a
  · intro a b f ξ
    exact stableMapLabelledCurveForgettingWitness_naturality_app Y T hT n β f ξ


end HodgeAtoms
