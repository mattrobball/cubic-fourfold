module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stabilization_projection_public.actualStabilizationWithSpec
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stabilization_projection.api

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Evaluation associativity in any bicategory: whiskering `μ : e₁ ≅ σ ≫ ρ` by `F`,
associating, whiskering `ν : ρ ≫ F ≅ F₁` by `σ`, and composing with `h : σ ≫ F₁ ≅ ev`
gives `e₁ ≫ F ≅ ev`. -/
private def firstMarkEvalChain
    {B : Type*} [Bicategory B] {a b c e : B}
    {e₁ : a ⟶ b} {σ : a ⟶ c} {ρ : c ⟶ b} {F : b ⟶ e} {F₁ : c ⟶ e} {ev : a ⟶ e}
    (μ : e₁ ≅ σ ≫ ρ) (ν : ρ ≫ F ≅ F₁) (h : σ ≫ F₁ ≅ ev) :
    e₁ ≫ F ≅ ev :=
  (Bicategory.whiskerRightIso μ F).trans
    ((Bicategory.associator σ ρ F).trans ((Bicategory.whiskerLeftIso σ ν).trans h))

/-- The universal-curve comparison, section and evaluation for any witness
of the actual first-mark stabilization specification. -/
@[blueprint "first_mark_stabilization_curve_comparison"]
theorem firstMarkStabilizationCurveComparison
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hβ : β ≠ 0) (act : ActualStabilizationData Y n β hβ) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n + 1) β
    let B := Over (Spec (.of ℂ))
    let Mn := (degreeStableMapProperty Y n β).fullsubcategory
    let Mn1 := (degreeStableMapProperty Y (n + 1) β).fullsubcategory
    let Mn1Lift := Mn1.comp catULift.{1}
    let hFG := HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β
    let hHG := HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y (n + 1) β
    let hFS := HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β
    let hHS := HilbertGraph.homologicalDegreeComponent_isStack.{0} Y (n + 1) β
    let DMn := StackOver.ofSlice Mn hFG hFS
    let DMn1 := StackOver.ofSlice Mn1 hHG hHS
    let Un := (universalCurveEvaluationsAndForgetting Y n β).1
    let Fn := (universalCurveEvaluationsAndForgetting Y n β).2.1
    let evn1 := (universalCurveEvaluationsAndForgetting Y (n + 1) β).2.2.2.1
    let qFirstSlice : Mn1 ⟶ Mn := act.val.1
    let qFirst : StackOver.Hom DMn1 DMn := act.val.2.1
    let eFirst : Mn1Lift ⟶ Un.1 := act.val.2.2.1
    let rContractionFirst : ∀ (S : B) (η : Mn1.obj ⟨op S⟩),
        η.obj.of.obj.curve.total ⟶
          ((qFirstSlice.app ⟨op S⟩).toFunctor.obj η).obj.of.obj.curve.total :=
      act.val.2.2.2
    IsCoherentSliceComparison
      (degreeForgetfulMorphism_realization Y (n + 1) β)
      (degreeForgetfulMorphism_realization Y n β) qFirstSlice qFirst.left ∧
    (∀ S : B, (eFirst.app ⟨op S⟩).toFunctor.IsEquivalence) ∧
    (∃ (θ : eFirst ≫ Un.2 ≅ liftStrongTrans.{1} qFirstSlice),
      ∀ (S : B) (η : Mn1.obj ⟨op S⟩),
        let y := (eFirst.app ⟨op S⟩).toFunctor.obj η
        let secY : S.left ⟶ y.fst.obj.of.obj.curve.total :=
          yoneda.preimage (y.snd.val.section_.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom)
        let θCurve : y.fst.obj.of.obj.curve.total ⟶
            ((qFirstSlice.app ⟨op S⟩).toFunctor.obj η).obj.of.obj.curve.total :=
          ((θ.hom.as.app ⟨op S⟩).toNatTrans.app η).down.hom.iso.hom.hom.curve.hom
        secY ≫ θCurve = η.obj.of.obj.curve.marking 0 ≫ rContractionFirst S η) ∧
    Nonempty (eFirst ≫ Fn ≅ evn1 0) := by
  obtain ⟨ρ, θe, hCoh, hEquiv, hSection, ⟨μe⟩, ⟨ν⟩⟩ :=
    act.curve_comparison_components
  have finCastIrrel {a b : ℕ} (h1 h2 : a = b) (i : Fin a) :
      Fin.cast h1 i = Fin.cast h2 i := by
    subst h1
    simp
  have hc : n + 1 - 1 + 1 = n + 1 := by omega
  have hcast0 : Fin.cast hc (0 : Fin (n + 1 - 1 + 1)) = (0 : Fin (n + 1)) :=
    Fin.ext (by simp)
  refine ⟨hCoh, hEquiv, ⟨θe, ?_⟩, ?_⟩
  · intro S η
    have hsec := hSection S η
    rw [finCastIrrel _ hc (0 : Fin (n + 1 - 1 + 1)), hcast0] at hsec
    exact hsec
  · rw [finCastIrrel _ hc (0 : Fin (n + 1 - 1 + 1)), hcast0] at μe
    exact ⟨firstMarkEvalChain μe ν (Iso.refl _)⟩

end HodgeAtoms.Stack
