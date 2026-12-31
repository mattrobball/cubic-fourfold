module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapCoherentAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.witness
public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.ha
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.ingredients
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.exists_unique_exact

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- The underlying action pseudofunctor of `trivialCoherentAction` is precomposition with
`Grothendieck.forget`. -/
theorem trivialCoherentAction_action_eq {C : Type 1} [Category.{0} C]
    (G : Cᵒᵖ ⥤ GrpCat.{0}) (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0, 1}) :
    (trivialCoherentAction G F).action =
      (Grothendieck.forget (deloopedPresheaf G)).toPseudofunctor.comp F := rfl

/-- The base projection of a Grothendieck object agrees with `Grothendieck.forget`. -/
theorem deloopedPresheaf_forget_obj_eq {C : Type 1} [Category.{0} C]
    (G : Cᵒᵖ ⥤ GrpCat.{0})
    (a : LocallyDiscrete (Grothendieck (deloopedPresheaf G))) :
    (⟨a.as.base⟩ : LocallyDiscrete Cᵒᵖ) =
      (Grothendieck.forget (deloopedPresheaf G)).toPseudofunctor.obj a := rfl

/-- The reassociation equality stated directly on `(trivialCoherentAction _ _).action`. -/
theorem stableMapLabelledCurveForgetting_ha_action
    (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (n : ℕ) :
    let S := Spec (CommRingCat.of ℂ)
    let B := trivialCoherentAction (yonedaGrp.obj T) (prestableCurveStack n S)
    let π := (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor
    B.action.comp catULift.{1} = π.comp ((prestableCurveStack n S).comp catULift.{1}) :=
  stableMapLabelledCurveForgetting_ha T n

/-- The witness ingredients restated with `deloopedPresheaf` folded and `(trivialCoherentAction _ _).action`
un-unfolded, so the final assembly checks in a single step with zero heavy unfolding. -/
theorem stableMapLabelledCurveForgetting_ingredients_folded
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let S := Spec (CommRingCat.of ℂ)
    letI := degreeStableMapProperty_isClosed Y n β
    let A := degreeStableMapCoherentAction Y T hT n β
    let B := trivialCoherentAction (yonedaGrp.obj T) (prestableCurveStack n S)
    let π := (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor
    let ordinary := degreeForgetfulMorphism Y n β
    let hB := trivialCoherentAction_action_eq (yonedaGrp.obj T) (prestableCurveStack n S)
    let d₀ := stableMapLabelledCurveForgettingWitness Y T hT n β
    ∃ R : ∀ U : LocallyDiscrete (Over S)ᵒᵖ,
        (prestableCurveStack n S).obj U ⥤
          ((Over.forget S).op.toPseudofunctor.comp (markedCurveFamilies.{0} n)).obj U,
      (∀ U, ∀ {X₁ X₂ : (prestableCurveStack n S).obj U}, (R U).obj X₁ = (R U).obj X₂ → X₁ = X₂) ∧
      (∀ U, ∀ {X₁ X₂ : (prestableCurveStack n S).obj U} (f g : X₁ ⟶ X₂),
        (R U).map f = (R U).map g → f = g) ∧
      (∀ U, ((markedCurveStackLiftToFamilies n S).app U).toFunctor =
        (ULiftHom.down : ULiftHom.{1} ((prestableCurveStack n S).obj U) ⥤
          (prestableCurveStack n S).obj U) ⋙ R U) ∧
      (∀ {U₁ U₂ : LocallyDiscrete (Over S)ᵒᵖ} (g : U₁ ⟶ U₂) (z : (prestableCurveStack n S).obj U₁),
        (((Over.forget S).op.toPseudofunctor.comp (markedCurveFamilies.{0} n)).map g).toFunctor.obj ((R U₁).obj z) =
          (R U₂).obj (((prestableCurveStack n S).map g).toFunctor.obj z)) ∧
      (∀ {U₁ U₂ : LocallyDiscrete (Over S)ᵒᵖ} (g : U₁ ⟶ U₂) (z : (prestableCurveStack n S).obj U₁),
        ((markedCurveStackLiftToFamilies n S).naturality g).hom.toNatTrans.app (ULiftHom.objUp.{1, 1} z) ≍
          𝟙 ((R U₂).obj (((prestableCurveStack n S).map g).toFunctor.obj z))) ∧
      (∀ a : LocallyDiscrete (Grothendieck (deloopedPresheaf (yonedaGrp.obj T))),
        ((ULiftHom.down : ULiftHom.{1} (A.action.obj a) ⥤ A.action.obj a) ⋙ (d₀.app a).toFunctor ⋙
          (ULiftHom.up : B.action.obj a ⥤ ULiftHom.{1} (B.action.obj a)) ⋙
          (eqToHom (congrArg (fun P : LocallyDiscrete (Grothendieck (deloopedPresheaf (yonedaGrp.obj T))) ⥤ᵖ Cat.{0, 1} =>
            (P.comp catULift.{1}).obj a) hB)).toFunctor ⋙
          ((markedCurveStackLiftToFamilies n S).app (π.obj a)).toFunctor) ≍
            (ordinary.app (π.obj a)).toFunctor) ∧
      (∀ {a b : LocallyDiscrete (Grothendieck (deloopedPresheaf (yonedaGrp.obj T)))} (f : a ⟶ b)
          (ξ : (A.action.comp catULift.{1}).obj a),
        (R (π.obj b)).map
          ((eqToHom (congrArg (fun P : LocallyDiscrete (Grothendieck (deloopedPresheaf (yonedaGrp.obj T))) ⥤ᵖ Cat.{0, 1} =>
            P.obj b) hB)).toFunctor.map
            ((d₀.naturality f).hom.toNatTrans.app (ULiftHom.objDown.{1, 1} ξ))) ≍
          (ordinary.naturality (π.map f)).hom.toNatTrans.app ξ) := by
  let := degreeStableMapProperty_isClosed Y n β
  obtain ⟨R, h1, h2, h3, h4, h5, h6, h7⟩ :=
    stableMapLabelledCurveForgetting_ingredients Y T hT n β
  refine ⟨R, h1, h2, h3, h4, h5, ?_, ?_⟩
  · intro a
    rw [eqToHom_refl]
    exact (heq_of_eq (congrArg
      (fun G => ULiftHom.down ⋙ ((stableMapLabelledCurveForgettingWitness Y T hT n β).app a).toFunctor ⋙
        ULiftHom.up ⋙ G)
      (Functor.id_comp ((markedCurveStackLiftToFamilies n (Spec (CommRingCat.of ℂ))).app
        ((Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor.obj a)).toFunctor))).trans (h6 a)
  · intro a b f ξ
    simpa [eqToHom_refl] using h7 f ξ

end HodgeAtoms
