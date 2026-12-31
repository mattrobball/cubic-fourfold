module

public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.reindex_helpers
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.action_reindex
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api.reindex

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "Base" => Spec (CommRingCat.of ℂ)

variable (Y : SmoothProjectiveComplexVariety) (T : Grp (Over Base))
  (hT : IsSplitTorusOver T) [ModObj T.X Y.over] (n : ℕ)
  (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
  (σ : Equiv.Perm (Fin n))

/-- On a fixed-degree family the evaluation of the relabelled map at i is
the evaluation of the original map at σ i. -/
theorem degreeEvaluationOver_reindex (U : Over Base) (i : Fin n) :
    letI := degreeStableMapProperty_isClosed Y n β
    let P := degreeStableMapProperty Y n β
    let R := markedMapReindexSliceApp Y.structureMap n P σ
      (fun _ ξ h => degreeStableMapProperty_reindex Y n β ξ σ h) ⟨op U⟩
    ∀ x : P.fullsubcategory.obj ⟨op U⟩,
      degreeEvaluationOver Y n β U i (R.obj x) = degreeEvaluationOver Y n β U (σ i) x := by
  letI := degreeStableMapProperty_isClosed Y n β
  intro P R x
  rw [degreeEvaluationOver_eq_markedMapMark, degreeEvaluationOver_eq_markedMapMark]
  apply Over.OverMorphism.ext
  erw [markedMapMark_left, markedMapMark_left]
  rfl

/-- Relabelling on the coherent torus action intertwines the labelled
evaluation transformations at all markings. -/
theorem exists_degreeStableMapCoherentAction_reindex :
    letI := degreeStableMapProperty_isClosed Y n β
    let P := degreeStableMapProperty Y n β
    let A := degreeStableMapCoherentAction Y T hT n β
    ∃ t : A.action ⟶ A.action,
      (∀ i, t.app i = (markedMapReindexSliceApp Y.structureMap n P σ
        (fun _ ξ h => degreeStableMapProperty_reindex Y n β ξ σ h) ⟨i.as.base⟩).toCatHom) ∧
      ∀ i, t ≫ (stableMapLabelledEvaluation Y T hT n β i).choose =
        (stableMapLabelledEvaluation Y T hT n β (σ i)).choose := by
  letI := degreeStableMapProperty_isClosed Y n β
  intro P A
  let A₀ := TargetPresheafAction.ofModObj T Y.over
  obtain ⟨t, ht, _⟩ := exists_markedMapCoherentAction_reindex A₀ n P σ
    (fun _ ξ h => degreeStableMapProperty_reindex Y n β ξ σ h)
    (fun U g ξ hξ =>
      degreeStableMapProperty_intro (Y := Y) (n := n) (β := β)
        (torus_postcomp_preserves_degree Y T hT n β U g ξ
          (degreeStableMapProperty_degree (Y := Y) (n := n) (β := β) hξ))
        ((isStableMap_postcomp_iff ξ.of.obj (A₀.act U g).hom (A₀.act_snd U g)).2
          (degreeStableMapProperty_stable (Y := Y) (n := n) (β := β) hξ)))
  refine ⟨t, ht, fun i => (stableMapLabelledEvaluation Y T hT n β (σ i)).choose_spec.2 _ ?_⟩
  intro U x
  let u : LocallyDiscrete (Over Base)ᵒᵖ := ⟨op U⟩
  let J := (yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor
  let R := markedMapReindexSliceApp Y.structureMap n P σ
    (fun _ ξ h => degreeStableMapProperty_reindex Y n β ξ σ h) u
  let ev := (stableMapLabelledEvaluation Y T hT n β i).choose
  change ((ev.app (J.obj u)).toFunctor.obj ((t.app (J.obj u)).toFunctor.obj x)).down.as = _
  rw [ht]
  exact ((stableMapLabelledEvaluation Y T hT n β i).choose_spec.1 U (R.obj x)).trans
    (degreeEvaluationOver_reindex Y n β σ U i x)

end HodgeAtoms.Stack
