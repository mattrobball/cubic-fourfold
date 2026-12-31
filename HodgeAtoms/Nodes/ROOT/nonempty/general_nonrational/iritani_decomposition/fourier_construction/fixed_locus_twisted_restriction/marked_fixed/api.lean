module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.identity_evaluation
public import HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage
import all HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage
import all HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
import HodgeAtoms.Nodes.change.stable_map_slice_marked_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api

public section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T1" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Read a marked evaluation on the fibre over the identity complex point. -/
theorem bigJFixed_marked_slice (Y : SmoothProjectiveComplexVariety)
    (hT : IsSplitTorusOver T1) [ModObj (T1).X Y.over]
    (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (Z : FppfSliceStack S) (j : Fin n) :
    let X := stableMapEquivariantChowStack Y T1 hT n β (𝟙 T1)
    ∀ (p : Z.val ⟶ X.stack.val)
      (t : (StackOver.ofSlice Z.val Z.property.1 Z.property.2).X.toSchPseudofunctor.obj ⟨op S⟩)
      (x : ComplexPoint Y.over),
    let i := StackOver.ofSliceMap Z.property.1 X.stack.property.1 Z.property.2 X.stack.property.2 p
    let ev := stableMapMarkedEvaluationOver Y T1 hT n β (𝟙 T1) j
    pt (yoneda.obj Y.scheme) ((ev.left.app ⟨op S⟩).toFunctor.obj
      ((i.left.app ⟨op S⟩).toFunctor.obj t)) = x.left →
    ∃ q : Z.val.obj ⟨op (Over.mk (𝟙 S))⟩, degreeEvaluationOver Y n β (Over.mk (𝟙 S)) j
      ((p.app ⟨op (Over.mk (𝟙 S))⟩).toFunctor.obj q) = x := by
  intro X p t x i ev ht
  let := degreeStableMapProperty_isClosed Y n β
  obtain ⟨u, q, hq⟩ := exists_inclFibre_obj_eq (F := Z.val) (V := S) t
  have he : (degreeEvaluationOver Y n β (Over.mk u) j ((p.app ⟨op (Over.mk u)⟩).toFunctor.obj q)).left =
      x.left := by
    let y := (p.app ⟨op (Over.mk u)⟩).toFunctor.obj q
    let e : X.stack.val ⟶ Pseudofunctor.ofPresheaf.{1} (yoneda.obj Y.over) :=
      stableMapSliceMarkedEvaluation Y n β j
    have h := (sliceStackMapToScheme (X := X.stack) e).property (Over.mk u) y
    have hpt := congrArg (pt (yoneda.obj Y.scheme) (T := (Over.mk u).left)) (eq_of_heq h)
    have hm := congrArg (fun a : Over.mk u ⟶ Y.over => a.left)
      (stableMapSliceMarkedEvaluation_obj Y n β j (Over.mk u) y)
    have hi : ((i.left.app ⟨op S⟩).toFunctor.obj t) = SliceExtension.mk (F := X.stack.val) u y := by
      rw [← hq]
      exact StackOver.ofSliceMap_app_mk Z.property.1 X.stack.property.1 Z.property.2 X.stack.property.2 p u q
    rw [hi] at ht
    exact hm.symm.trans (hpt.symm.trans ht)
  have hu : u = 𝟙 S := by
    calc
      u = (degreeEvaluationOver Y n β (Over.mk u) j ((p.app ⟨op (Over.mk u)⟩).toFunctor.obj q)).left ≫
          Y.over.hom := (Over.w (degreeEvaluationOver Y n β (Over.mk u) j ((p.app ⟨op (Over.mk u)⟩).toFunctor.obj q))).symm
      _ = 𝟙 S := by rw [he]; exact Over.w x
  subst u
  have hx : degreeEvaluationOver Y n β (Over.mk (𝟙 S)) j
      ((p.app ⟨op (Over.mk (𝟙 S))⟩).toFunctor.obj q) = x := Over.OverMorphism.ext he
  exact ⟨q, hx⟩

/-- Degree evaluation is fixed on the identity-label restriction of a
coherent map out of the trivial action. -/
theorem bigJFixed_degree_fixed (Y : SmoothProjectiveComplexVariety)
    (hT : IsSplitTorusOver T1) [ModObj (T1).X Y.over]
    (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (Z : FppfSliceStack S) (j : Fin n) :
    letI := degreeStableMapProperty_isClosed Y n β
    let H := (stableMapEquivariantChowStack Y T1 hT n β (𝟙 T1)).stack.val
    let B := trivialCoherentAction (yonedaGrp.obj T1) Z.val
    ∀ (A : CoherentGroupPresheafAction (yonedaGrp.obj T1) H),
    A = degreeStableMapCoherentAction Y T1 hT n β →
    ∀ (f : B.action ⟶ A.action) (q : Z.val.obj ⟨op (Over.mk (𝟙 S))⟩),
    let J := (yonedaGrp.obj T1).singleObjSection.toFunctor.toPseudofunctor
    let p : Z.val ⟶ H := B.restrict ▸ A.restrict ▸ J.whiskerLeft f
    let x := degreeEvaluationOver Y n β (Over.mk (𝟙 S)) j
      ((p.app ⟨op (Over.mk (𝟙 S))⟩).toFunctor.obj q)
    ∀ g : ComplexPoint (T1).X, g • x = x := by
  intro H B A hA
  have hl : ∃ ev : A.action ⟶ (schemeActionPoints T1 Y.over ⋙ discreteCat.{0,1}).toPseudofunctor',
      ∀ (U : Over S) (y : H.obj ⟨op U⟩),
        let u : LocallyDiscrete (Over S)ᵒᵖ := ⟨op U⟩
        let e := congrArg (fun P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1} => P.obj u)
          A.restrict.symm
        let J := (yonedaGrp.obj T1).singleObjSection.toFunctor.toPseudofunctor
        ((ev.app (J.obj u)).toFunctor.obj ((eqToHom e).toFunctor.obj y)).down.as =
          degreeEvaluationOver Y n β U j y := by
    rw [hA]
    exact (stableMapLabelledEvaluation Y T1 hT n β j).exists
  obtain ⟨E, hE⟩ := hl
  intro f q J p x g
  have hg := bigJFixed_identity_evaluation T1 Y.over Z.val H A f E (Over.mk (𝟙 S)) q g
  have he := hE (Over.mk (𝟙 S)) ((p.app ⟨op (Over.mk (𝟙 S))⟩).toFunctor.obj q)
  exact (congrArg (fun y : Over.mk (𝟙 S) ⟶ Y.over => g • y) he.symm).trans (hg.trans he)

/-- Each marked evaluation of a complex point in the image of a coherent
map from a trivial action is fixed by the acting torus. -/
theorem bigJFixed_marked_fixed (Y : SmoothProjectiveComplexVariety)
    (hT : IsSplitTorusOver T1) [ModObj (T1).X Y.over]
    (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (Z : FppfSliceStack S) (j : Fin n) :
    let X := stableMapEquivariantChowStack Y T1 hT n β (𝟙 T1)
    let B := trivialCoherentAction (yonedaGrp.obj T1) Z.val
    ∀ (f : B.action ⟶ X.action.action)
      (t : (StackOver.ofSlice Z.val Z.property.1 Z.property.2).X.toSchPseudofunctor.obj ⟨op S⟩)
      (x : ComplexPoint Y.over),
    let i := coherentActionUnderlyingMap T1 Z B X.stack X.action f
    let ev := stableMapMarkedEvaluationOver Y T1 hT n β (𝟙 T1) j
    pt (yoneda.obj Y.scheme) ((ev.left.app ⟨op S⟩).toFunctor.obj
      ((i.left.app ⟨op S⟩).toFunctor.obj t)) = x.left →
    ∀ g : ComplexPoint (T1).X, g • x = x := by
  intro X B
  let := degreeStableMapProperty_isClosed Y n β
  have ha : X.action = degreeStableMapCoherentAction Y T1 hT n β := by
    as_aux_lemma =>
      exact CoherentGroupPresheafAction.restrictGroup_yonedaGrp_id T1
        (degreeStableMapCoherentAction Y T1 hT n β)
  suffices ∀ (A : CoherentGroupPresheafAction (yonedaGrp.obj T1) X.stack.val),
      A = degreeStableMapCoherentAction Y T1 hT n β →
      ∀ (f : B.action ⟶ A.action)
        (t : (StackOver.ofSlice Z.val Z.property.1 Z.property.2).X.toSchPseudofunctor.obj ⟨op S⟩)
        (x : ComplexPoint Y.over),
      let i := coherentActionUnderlyingMap T1 Z B X.stack A f
      let ev := stableMapMarkedEvaluationOver Y T1 hT n β (𝟙 T1) j
      pt (yoneda.obj Y.scheme) ((ev.left.app ⟨op S⟩).toFunctor.obj
        ((i.left.app ⟨op S⟩).toFunctor.obj t)) = x.left →
      ∀ g : ComplexPoint (T1).X, g • x = x from this X.action ha
  intro A hA f t x i ev ht
  let J := (yonedaGrp.obj T1).singleObjSection.toFunctor.toPseudofunctor
  let p : Z.val ⟶ X.stack.val := B.restrict ▸ A.restrict ▸ J.whiskerLeft f
  have hi : i = StackOver.ofSliceMap Z.property.1 X.stack.property.1
      Z.property.2 X.stack.property.2 p := coherentActionUnderlyingMap_eq T1 Z B X.stack A f
  rw [hi] at ht
  obtain ⟨q, hx⟩ := bigJFixed_marked_slice Y hT n β Z j p t x ht
  intro g
  have hu := bigJFixed_degree_fixed Y hT n β Z j A hA f q g
  exact (congrArg (fun y : ComplexPoint Y.over => g • y) hx.symm).trans (hu.trans hx)

end HodgeAtoms
