module

public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.concrete_eqs
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.trivial_action

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- Lift a comparison on the fixed-degree action through a fibrewise faithful realization. -/
theorem stableMapLabelledCurveForgetting_lift (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let S := Spec (CommRingCat.of ℂ)
    letI := degreeStableMapProperty_isClosed Y n β
    let A := degreeStableMapCoherentAction Y T hT n β
    ∀ (P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}),
    let B := trivialCoherentAction (yonedaGrp.obj T) P
    let π := (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor
    ∀ (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1})
      (W : P.comp catULift.{1} ⟶ F)
      (ordinary : (degreeStableMapProperty Y n β).fullsubcategory.comp catULift.{1} ⟶ F)
      (d₀ : A.action ⟶ B.action),
    let hB := trivialCoherentAction_action_eq (yonedaGrp.obj T) P
    (∃ R : ∀ U : LocallyDiscrete (Over S)ᵒᵖ,
        P.obj U ⥤
          F.obj U,
      (∀ U, ∀ {X₁ X₂ : P.obj U}, (R U).obj X₁ = (R U).obj X₂ → X₁ = X₂) ∧
      (∀ U, ∀ {X₁ X₂ : P.obj U} (f g : X₁ ⟶ X₂),
        (R U).map f = (R U).map g → f = g) ∧
      (∀ U, (W.app U).toFunctor =
        (ULiftHom.down : ULiftHom.{1} (P.obj U) ⥤
          P.obj U) ⋙ R U) ∧
      (∀ {U₁ U₂ : LocallyDiscrete (Over S)ᵒᵖ} (g : U₁ ⟶ U₂) (z : P.obj U₁),
        (F.map g).toFunctor.obj ((R U₁).obj z) =
          (R U₂).obj ((P.map g).toFunctor.obj z)) ∧
      (∀ {U₁ U₂ : LocallyDiscrete (Over S)ᵒᵖ} (g : U₁ ⟶ U₂) (z : P.obj U₁),
        (W.naturality g).hom.toNatTrans.app (ULiftHom.objUp.{1, 1} z) ≍
          𝟙 ((R U₂).obj ((P.map g).toFunctor.obj z))) ∧
      (∀ a : LocallyDiscrete (Grothendieck (deloopedPresheaf (yonedaGrp.obj T))),
        ((ULiftHom.down : ULiftHom.{1} (A.action.obj a) ⥤ A.action.obj a) ⋙ (d₀.app a).toFunctor ⋙
          (ULiftHom.up : B.action.obj a ⥤ ULiftHom.{1} (B.action.obj a)) ⋙
          (eqToHom (congrArg (fun P : LocallyDiscrete (Grothendieck (deloopedPresheaf (yonedaGrp.obj T))) ⥤ᵖ Cat.{0, 1} =>
            (P.comp catULift.{1}).obj a) hB)).toFunctor ⋙
          (W.app (π.obj a)).toFunctor) ≍
            (ordinary.app (π.obj a)).toFunctor) ∧
      (∀ {a b : LocallyDiscrete (Grothendieck (deloopedPresheaf (yonedaGrp.obj T)))} (f : a ⟶ b)
          (ξ : (A.action.comp catULift.{1}).obj a),
        (R (π.obj b)).map
          ((eqToHom (congrArg (fun P : LocallyDiscrete (Grothendieck (deloopedPresheaf (yonedaGrp.obj T))) ⥤ᵖ Cat.{0, 1} =>
            P.obj b) hB)).toFunctor.map
            ((d₀.naturality f).hom.toNatTrans.app (ULiftHom.objDown.{1, 1} ξ))) ≍
          (ordinary.naturality (π.map f)).hom.toNatTrans.app ξ)) →
    have ha : (π.comp P).comp catULift.{1} =
          π.comp (P.comp catULift.{1}) := by
        simp only [Pseudofunctor.comp, Pseudofunctor.mk.injEq]
        constructor
        · rfl
        · constructor <;> apply heq_of_eq <;> funext <;> apply Iso.ext <;>
            simp [PrelaxFunctor.map₂Iso] <;> rfl
    let reassoc := eqToHom ha
    ∀ (L : B.action.comp catULift.{1} ⟶ π.comp F),
      L = reassoc ≫ π.whiskerLeft W →
    ∃! d : A.action ⟶ B.action,
      let lifted := liftStrongTrans.{1} d ≫ L
      (∀ a, (lifted.app a).toFunctor ≍ (ordinary.app ⟨a.as.base⟩).toFunctor) ∧
      ∀ {a b} (f : a ⟶ b) (ξ : (A.action.comp (catULift.{1})).obj a),
        (lifted.naturality f).hom.toNatTrans.app ξ ≍
          (ordinary.naturality (π.map f)).hom.toNatTrans.app ξ := by
  let := degreeStableMapProperty_isClosed Y n β
  refine fun P F W ordinary d₀ ingredients => ?_
  refine ingredients.elim fun R h => ?_
  intro ha _reassoc L hL
  subst L
  have q := existsUnique_trivialAction_of_lift_eq (yonedaGrp.obj T)
    (degreeStableMapProperty Y n β).fullsubcategory P
    (degreeStableMapCoherentAction Y T hT n β).action F W ordinary d₀ ha
    (fun _ ξ => ξ)
    R h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2
  exact q

end HodgeAtoms
