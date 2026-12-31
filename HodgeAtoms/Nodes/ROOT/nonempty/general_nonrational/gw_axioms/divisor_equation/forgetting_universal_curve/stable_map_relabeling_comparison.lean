module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data
public import HodgeAtoms.Nodes.«def».stable_map_marking_relabeling
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data_public.IsCoherentSliceComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism_realization
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stable_map_constructed_relabeling_comparison

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Permuting markings induces equivalences of the slice presentation and the stable-map
realization. The equivalences agree with the curve pullbacks and permute the evaluations. -/
@[blueprint "stable_map_relabeling_comparison"]
theorem stableMapRelabelingComparison
    (Y : SmoothProjectiveComplexVariety) (m : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (σ : Equiv.Perm (Fin m)) :
    letI := degreeStableMapProperty_isClosed Y m β
    let B := Over (Spec (.of ℂ))
    let P := degreeStableMapProperty Y m β
    let M := stableMapDMRealization Y m β
    let ev := (universalCurveEvaluationsAndForgetting Y m β).2.2.2.1
    ∀ (hP : ∀ (S : LocallyDiscrete Bᵒᵖ)
        (η : (markedMapSlicePseudofunctor Y.structureMap m).obj S),
        P.prop S η → P.prop S ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩),
    ∃ (rSlice : P.fullsubcategory ⟶ P.fullsubcategory)
      (hApp : ∀ S, (rSlice.app S).toFunctor = markedMapReindexSliceApp Y.structureMap m P σ hP S)
      (r : StackOver.Hom M M),
      IsMarkedMapReindexSliceNat Y.structureMap m P σ hP rSlice hApp ∧
      (∀ (S : Scheme.{0}) (x : M.X.toSchPseudofunctor.obj ⟨op S⟩),
        (r.left.app ⟨op S⟩).toFunctor.obj x = stableMapMarkingRelabeling Y m β σ x) ∧
      IsCoherentSliceComparison
        (degreeForgetfulMorphism_realization Y m β)
        (degreeForgetfulMorphism_realization Y m β) rSlice r.left ∧
      (∀ S : B, (rSlice.app ⟨op S⟩).toFunctor.IsEquivalence) ∧
      (∀ S : Scheme.{0}, (r.left.app ⟨op S⟩).toFunctor.IsEquivalence) ∧
      (∀ i : Fin m, Nonempty (liftStrongTrans.{1} rSlice ≫ ev i ≅ ev (σ i))) := by
  letI := degreeStableMapProperty_isClosed Y m β
  intro B P M ev hP
  exact ⟨markedMapReindexSlice Y.structureMap m P σ hP,
    markedMapReindexSlice_app Y.structureMap m P σ hP,
    stableMapRelabelingMorphism Y m β σ,
    stableMapConstructedRelabelingComparison Y m β σ hP⟩

end HodgeAtoms.Stack
