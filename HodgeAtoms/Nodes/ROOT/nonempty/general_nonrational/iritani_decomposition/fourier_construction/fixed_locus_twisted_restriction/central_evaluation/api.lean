module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_inputs
public import HodgeAtoms.Nodes.change.stable_map_slice_marked_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.slice_stack_map_to_scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pullback_id

public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack HodgeAtoms.Nodes.«def».stack_layer.slice_extension
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Base(" G ")" => StackOver.ofSlice (G).val (G).property.1 (G).property.2

/-- Joint evaluation on the fixed-degree slice projects to the actual
central marks. The identification used for the cone also preserves
the joint evaluation and the pulled-back bundles. -/
theorem bigJFixed_central_evaluation (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint F.over)) :
    let _hF := degreeStableMapProperty_isClosed F n β
    let H : FppfSliceStack S := ⟨(degreeStableMapProperty F n β).fullsubcategory,
      HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} F n β,
      HilbertGraph.homologicalDegreeComponent_isStack.{0} F n β⟩
    let M := stableMapDMRealization F n β
    let Fn := schemePower F.over n
    let ev := evaluationProductMorphism F n β
    let mark := fun j => (sliceStackMapToScheme (X := H) (V := F.over)
      (stableMapSliceMarkedEvaluation F n β j)).val
    dmFiniteTypeProperStacks.IsProperStack (Base(H)) ∧
    ∃ fev : StackOver.Hom (Base(H)) (schemeOverStack Fn),
    (∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ) z j,
      (((fev.left.app V).toFunctor.obj z).down.as ≫ WidePullback.π (fun _ : Fin n => F.over.hom) j) =
        (((mark j).left.app V).toFunctor.obj z).down.as) ∧
    ∀ (p : StackOver.Hom M (Base(H))),
    (∃ e : M = Base(H), p = eqToHom (congrArg StackOver.toOver e)) →
    (∀ o, (ev.left.app ⟨op S⟩).toFunctor.obj o =
      (fev.left.app ⟨op S⟩).toFunctor.obj ((p.left.app ⟨op S⟩).toFunctor.obj o)) ∧
    ∀ N : StackFiniteLocallyFreeModule (schemeStack Fn.left),
      stackFiniteLocallyFree_pullback p.left (stackFiniteLocallyFree_pullback fev.left N) =
        stackFiniteLocallyFree_pullback ev.left N := by
  intro hF H M Fn ev mark
  refine ⟨(stableMapDMRealization_properties.{0} F n β).2.2.2.2.2, ev, ?_, ?_⟩
  · rintro ⟨⟨R⟩⟩ z j
    obtain ⟨s,q,hq⟩ := exists_inclFibre_obj_eq (F := H.val) (V := R) z
    subst z
    have hm := (sliceStackMapToScheme (X := H) (V := F.over)
      (stableMapSliceMarkedEvaluation F n β j)).property (Over.mk s) q
    have h := evaluationProductMorphism_onFamily F n β R s q
    have hh := schemePowerLift_proj F.over n (fun i => degreeEvaluationOver F n β (Over.mk s) i q) j
    have hv := stableMapSliceMarkedEvaluation_obj F n β j (Over.mk s) q
    refine (congrArg (fun u => u ≫ WidePullback.π (fun _ : Fin n => F.over.hom) j) h).trans ?_
    refine (congrArg Over.Hom.left hh).trans ?_
    exact (congrArg Over.Hom.left hv.symm).trans
      (congrArg (fun v : ULift.{1} (Discrete (R ⟶ F.scheme)) => v.down.as) (eq_of_heq hm).symm)
  · rintro p ⟨e,rfl⟩
    exact ⟨fun _ => rfl, fun N => stackFiniteLocallyFree_pullback_id_eq
      (stackFiniteLocallyFree_pullback ev.left N)⟩
end HodgeAtoms
