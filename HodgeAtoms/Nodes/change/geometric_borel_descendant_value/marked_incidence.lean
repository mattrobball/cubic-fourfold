module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_chow_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

set_option backward.isDefEq.respectTransparency false in
/-- The locus swept out by a given marking at fixed degree is compact. -/
theorem isCompact_markedMapImage (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) (i : Fin n) :
    letI := degreeStableMapProperty_isClosed Y n β
    IsCompact {x : ComplexPoint Y.over |
      ∃ ξ : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk (𝟙 S))⟩,
        markedMapMark n i ξ.obj = x} := by
  letI := degreeStableMapProperty_isClosed Y n β
  let Yn := schemePower Y.over n
  have hYnProps := (schemePower_projective_integral Y n)
  letI : AlgebraicGeometry.IsIntegral Yn.left := hYnProps.1
  letI : IsLocallyNoetherian Yn.left := hYnProps.2.1
  letI : IsProjective Yn.hom := hYnProps.2.2.1
  letI : LocallyOfFiniteType Yn.hom := hYnProps.2.2.2.1
  letI : IsSeparated Yn.hom := hYnProps.2.2.2.2.1
  letI : QuasiCompact Yn.hom := hYnProps.2.2.2.2.2
  letI : Yn.left.Over (Spec (.of ℂ)) := ⟨Yn.hom⟩
  letI : LocallyOfFiniteType (Yn.left ↘ Spec (.of ℂ)) := hYnProps.2.2.2.1
  let M := stableMapDMRealization Y n β
  obtain ⟨hf, _, hMft, hMdm, hMsep, hMprop⟩ := stableMapDMRealization_properties.{0} Y n β
  have hM : IsDeligneMumford M.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack M :=
    ⟨hMdm, hMsep, hMft⟩
  let YnStack : StackOver (Spec (.of ℂ)) := ⟨schemeStack Yn.left, schemeStackMap Yn.hom⟩
  have hYn : IsDeligneMumford YnStack.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack YnStack ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack YnStack :=
    schemeStackOver_dm_ft Yn
  let ev : StackOver.Hom M YnStack := evaluationProductMorphism Y n β
  have hEvProper : IsProperMorphismDMStacks hM hYn ev :=
    properDMStack_hom_isProper hM hYn hMprop ev
  have hc := isClosed_complex_evaluation_image hM Yn hYn ev hEvProper
  let pr : ComplexPoint Yn → ComplexPoint Y.over := schemePowerProjTop Y.over n i
  have hp : Continuous pr := (schemePowerProjTop Y.over n i).hom.continuous
  let B := Over.mk (𝟙 S)
  let K := (degreeStableMapProperty Y n β).fullsubcategory
  let j := inclFibre (F := K) S (𝟙 S)
  let pts (ξ : K.obj ⟨op B⟩) : ComplexPoint Yn :=
    schemePowerLift Y.over n (fun k => degreeEvaluationOver Y n β B k ξ)
  have he (ξ : K.obj ⟨op B⟩) :
      (((ev.left.app ⟨op S⟩).toFunctor.obj (j.obj ξ)).down.as) = (pts ξ).left :=
    evaluationProductMorphism_onFamily Y n β S (𝟙 S) ξ
  have hpr (ξ : K.obj ⟨op B⟩) : pr (pts ξ) = markedMapMark n i ξ.obj :=
    (schemePowerLift_proj Y.over n (fun k => degreeEvaluationOver Y n β B k ξ) i).trans
      (degreeEvaluationOver_eq_markedMapMark Y n β B i ξ)
  convert hc.isCompact.image hp using 1
  ext x
  constructor
  · rintro ⟨ξ, rfl⟩
    refine ⟨pts ξ, ⟨j.obj ξ, ?_, he ξ⟩, hpr ξ⟩
    exact ((hf S (𝟙 S)).2 (j.obj ξ)).mpr ⟨ξ, rfl⟩
  · rintro ⟨z, ⟨m, hm, hz⟩, rfl⟩
    obtain ⟨ξ, hξ⟩ := ((hf S (𝟙 S)).2 m).mp hm
    have h : pts ξ = z := by
      apply Over.OverMorphism.ext
      exact (he ξ).symm.trans (by rw [hξ]; exact hz)
    exact ⟨ξ, (hpr ξ).symm.trans (congrArg pr h)⟩

end HodgeAtoms
