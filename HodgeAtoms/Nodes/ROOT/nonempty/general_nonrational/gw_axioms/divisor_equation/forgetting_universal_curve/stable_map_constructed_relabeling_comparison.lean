module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver.api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.evaluation_perm_private.helpers_0
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stable_map_relabeling_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stable_map_relabeling_morphism.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data
public import HodgeAtoms.Nodes.«def».stable_map_marking_relabeling
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data_public.IsCoherentSliceComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism_realization
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Permuting markings induces equivalences of the slice presentation and the stable-map
realization. The equivalences agree with the curve pullbacks and permute the evaluations. -/
@[blueprint "stable_map_constructed_relabeling_comparison"]
theorem stableMapConstructedRelabelingComparison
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
      let rSlice := markedMapReindexSlice Y.structureMap m P σ hP
      let hApp := markedMapReindexSlice_app Y.structureMap m P σ hP
      let r := stableMapRelabelingMorphism Y m β σ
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
  have hInv : ∀ (S : LocallyDiscrete Bᵒᵖ)
      (η : (markedMapSlicePseudofunctor Y.structureMap m).obj S),
      P.prop S η → P.prop S ⟨⟨η.of.obj.reindex σ.symm.toEmbedding, η.of.property⟩⟩ :=
    fun S η hη => degreeStableMapProperty_reindex Y m β (T := S) η σ.symm hη
  let rSlice := markedMapReindexSlice Y.structureMap m P σ hP
  have hThin (S : LocallyDiscrete Bᵒᵖ)
      (x y : (universalTargetCodomain Y).obj S) : Subsingleton (x ⟶ y) := by
    let u : Discrete (S.as.unop.left ⟶ Y.scheme) := ULift.down x
    let v : Discrete (S.as.unop.left ⟶ Y.scheme) := ULift.down y
    change Subsingleton (ULift (u ⟶ v))
    infer_instance
  have hEval (i : Fin m) : Nonempty (liftStrongTrans.{1} rSlice ≫ ev i ≅ ev (σ i)) := by
    refine ⟨Pseudofunctor.StrongTrans.isoMk (fun S => ?_) (fun {S T} f => ?_)⟩
    · refine Cat.Hom.isoMk (NatIso.ofComponents (fun x => eqToIso ?_) (fun _ => ?_))
      · change ((evaluationMorphisms Y m β i).app S).toFunctor.obj
            (((liftStrongTrans.{1} rSlice).app S).toFunctor.obj x) =
          ((evaluationMorphisms Y m β (σ i)).app S).toFunctor.obj x
        rw [liftStrongTrans_app]
        have he := congrArg Over.Hom.left
          (degreeEvaluationOver_relabel Y m β σ hP rSlice
            (markedMapReindexSlice_app Y.structureMap m P σ hP) S.as.unop x i)
        have hLeft := degreeEvaluationOver_left_eq_eval Y m β S.as.unop i
          ((rSlice.app ⟨op S.as.unop⟩).toFunctor.obj x)
        have hRight := degreeEvaluationOver_left_eq_eval Y m β S.as.unop (σ i) x
        exact congrArg (fun f => ULift.up (Discrete.mk f)) (hLeft.symm.trans (he.trans hRight))
      · exact @Subsingleton.elim _ (hThin S _ _) _ _
    · apply Cat.Hom₂.ext
      ext x
      exact @Subsingleton.elim _ (hThin T _ _) _ _
  exact ⟨markedMapReindexSlice_isNat Y.structureMap m P σ hP,
    stableMapRelabelingMorphism_obj Y m β σ,
    stableMapRelabelingMorphism_isCoherentSliceComparison Y m β σ,
    fun S => markedMapReindexSlice_isEquivalence Y.structureMap m P σ hP hInv S,
    stableMapRelabelingMorphism_isEquivalence Y m β σ, hEval⟩

end HodgeAtoms.Stack
