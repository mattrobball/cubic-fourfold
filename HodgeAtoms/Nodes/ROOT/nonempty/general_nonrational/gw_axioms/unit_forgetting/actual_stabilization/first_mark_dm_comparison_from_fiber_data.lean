module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data_public.IsCoherentSliceComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_is_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.coherent_slice_comparison_of_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.test_product_of_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api.of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_flat.etale_factor_of_space_rep_scheme
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.PureRelativeDimension

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Bicategory
open TauCeti TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

@[blueprint "first_mark_dm_comparison_from_fiber_data"]
theorem firstMarkDMComparisonFromFiberData
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (n : ℕ)
    [hClosed : (degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    [hClosed1 : (degreeStableMapProperty Y (n - 1) β).IsClosedUnderMapObj] :
    let Mn := (degreeStableMapProperty Y n β).fullsubcategory
    let Mn1 := (degreeStableMapProperty Y (n - 1) β).fullsubcategory
    let MnLift := Mn.comp catULift.{1}
    let hFG := HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β
    let hHG := HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y (n - 1) β
    let hFS := HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β
    let hHS := HilbertGraph.homologicalDegreeComponent_isStack.{0} Y (n - 1) β
    let DMn := StackOver.ofSlice Mn hFG hFS
    let DMn1 := StackOver.ofSlice Mn1 hHG hHS
    let Un1 := (universalCurveEvaluationsAndForgetting Y (n - 1) β).1
    ∀ (qSlice : Mn ⟶ Mn1)
      (curveMap : MnLift ⟶ Un1.1)
      (θCurve : curveMap ≫ Un1.2 ≅ liftStrongTrans.{1} qSlice),
      (∀ S : Over (Spec (.of ℂ)), (curveMap.app ⟨op S⟩).toFunctor.IsEquivalence) →
      ∀ (q : StackOver.Hom DMn DMn1)
        (totalComparison :
          Pseudofunctor.CoGrothendieck.map q.left ⋙
              sliceExtensionTotalComparison Mn1 ≅
            sliceExtensionTotalComparison Mn ⋙
              Pseudofunctor.CoGrothendieck.map qSlice)
        (comparisonOverIdentity : ∀ x,
          (Pseudofunctor.CoGrothendieck.forget Mn1).IsHomLift
            (𝟙 ((sliceExtensionTotalComparison Mn).obj x).base)
            (totalComparison.hom.app x)),
        IsCoherentSliceComparison rfl rfl qSlice q.left ∧
        IsProperStack q.left ∧
        IsRepresentableWith (HoldsViaSome @Flat) q.left ∧
        IsFlatMorphismDMStacks q.left ∧
        IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) q.left ∧
        IsPureRelativeDimensionDMStacks q.left 1 := by
  intro Mn Mn1 MnLift hFG hHG hFS hHS DMn DMn1 Un1 qSlice curveMap θCurve hFiberEquiv
    q totalComparison comparisonOverIdentity
  have hcoh : IsCoherentSliceComparison rfl rfl qSlice q.left :=
    coherentSliceComparison_of_total qSlice q.left totalComparison comparisonOverIdentity
  have htest : ∀ (T : Scheme.{0})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans (sliceExtension Mn1)),
      ∃ (C : Scheme.{0}) (π : C ⟶ T), PrestableFamily π ∧
        ∃ Rrep : SpaceRep q.left t, ∃ e : Rrep.space ≅ yoneda.obj C,
          Rrep.toBase = e.hom ≫ yoneda.map π := by
    intro T t
    let a := (t.app ⟨op T⟩).toFunctor.obj (ULiftHom.objUp.{1, 0} ⟨⟨𝟙 T⟩⟩)
    have hex : ∃ (g : T ⟶ Spec (.of ℂ)) (ξ : Mn1.obj ⟨op (Over.mk g)⟩),
        SliceExtension.mk (F := Mn1) g ξ = a :=
      ⟨_, _, SliceExtension.mk_eta (F := Mn1) a⟩
    obtain ⟨g, ξ, ha⟩ := hex
    let A := Over.mk g
    let ξ' : (Mn1.comp catULift.{1}).obj ⟨op A⟩ := ULiftHom.objUp.{1, 0} ξ
    obtain ⟨cl, atId, e, he, hpt, -⟩ := universalFamilyIdentification.{0, 0, 0, 0, 0} Y (n - 1) β
    refine ⟨ξ.obj.of.obj.curve.total, ξ.obj.of.obj.curve.toBase, inferInstance, ?_⟩
    exact testProductOfSlice (F := Mn) (G := Mn1) (U := Un1.1)
      qSlice Un1.2 q.left hcoh curveMap θCurve hFiberEquiv T g ξ
      (cl A ξ') (atId A ξ') t (eqToIso ha.symm) _ _ (e A ξ')
      (fun R => he A R ξ') (fun R x => (hpt A R ξ' x).1)
  have hprops : ∀ (T : Scheme.{0})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans (sliceExtension Mn1)),
      ∃ R : SpaceRep q.left t, IsProperHom R.toBase ∧ HoldsViaSome @Flat R.toBase ∧
        HoldsViaSome @LocallyOfFinitePresentation R.toBase := by
    intro T t
    obtain ⟨C, π, hπ, R, e, he⟩ := htest T t
    have hp : IsProperHom (yoneda.map π) :=
      (scheme_agreement π).2.2.2.2.2.2.2.2.mpr hπ.toIsProper
    let a : EtalePresentation R.space :=
      ⟨C, e.inv, TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso _⟩
    have ha : yoneda.preimage (a.a ≫ R.toBase) = π := by
      change yoneda.preimage (e.inv ≫ R.toBase) = π
      rw [he, Iso.inv_hom_id_assoc, yoneda.preimage_map]
    refine ⟨R, (isProperHom_iff_of_iso e he.symm).mpr hp, ⟨a, ?_⟩, ⟨a, ?_⟩⟩
    · rw [ha]
      infer_instance
    · rw [ha]
      infer_instance
  refine ⟨hcoh, (IsProperStack.iff_representable _).mpr ?_, ?_, ?_, ?_, ?_⟩
  · refine (isRepresentableWith_iff _).mpr ⟨DMn.X.isGroupoid, DMn1.X.isGroupoid, ?_⟩
    intro T t
    obtain ⟨R, hp, -⟩ := hprops T t
    exact ⟨R, hp⟩
  · refine (isRepresentableWith_iff _).mpr ⟨DMn.X.isGroupoid, DMn1.X.isGroupoid, ?_⟩
    intro T t
    obtain ⟨R, -, hf, -⟩ := hprops T t
    exact ⟨R, hf⟩
  · intro T t U p hp _
    obtain ⟨C, π, hπ, R, e, he⟩ := htest T t
    obtain ⟨u, hu, h⟩ := etale_factor_of_spaceRep_scheme R e π he p hp
    rw [h]
    infer_instance
  · refine (isRepresentableWith_iff _).mpr ⟨DMn.X.isGroupoid, DMn1.X.isGroupoid, ?_⟩
    intro T t
    obtain ⟨R, -, -, hl⟩ := hprops T t
    exact ⟨R, hl⟩
  · intro T t
    refine ⟨exists_etale_surjective_atlas_of_dm_base_change
      (X := DMn) (Y := DMn1) (stableMapDMRealization_dm Y n β)
      (stableMapDMRealization_dm Y (n - 1) β) q T t, ?_⟩
    intro U p hp _
    obtain ⟨C, π, hπ, R, e, he⟩ := htest T t
    obtain ⟨u, hu, h⟩ := etale_factor_of_spaceRep_scheme R e π he p hp
    rw [h]
    let _ := (hπ.atWorstNodalOfRelativeDimensionOne.comp_of_etale u).syntomic
    infer_instance

end HodgeAtoms.Stack
