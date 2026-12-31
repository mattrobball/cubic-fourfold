module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.sheaf_cochain_dual
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules_isEquivalence_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dual_picard_slice_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.pullback_sheaf_cochain_dual_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.slice_chart_geometric_morphism
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.section_order_chart_slice_comparison_normalized

public section

open CategoryTheory AlgebraicGeometry Opposite HodgeAtoms.Stack MonoidalCategory
open CategoryTheory.Limits
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

/-- The signed termwise dual commutes with the transport of a two-term finite locally
free complex from an etale chart to the slice of the small etale site over it. -/
@[blueprint "chart_slice_dual_transport"]
theorem chartSlice_sheafCochainDual_transport {X : StackInGroupoids.{0}}
    (hDM : IsDeligneMumford X)
    (U : Stack.AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    [HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over U)))]
    [HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (Stack.ofAlgSpace U.V).toSchPseudofunctor)))]
    (Pres : CochainComplex (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (Stack.ofAlgSpace U.V).toSchPseudofunctor))) ℤ)
    (hPzero : ∀ n : ℤ, n ≠ -1 → n ≠ 0 → Limits.IsZero (Pres.X n))
    (hPflf : ∀ n : ℤ, n = -1 ∨ n = 0 →
      SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing (Stack.ofAlgSpace U.V).toSchPseudofunctor))
        (Pres.X n)) :
    haveI := Stack.normalChartSliceModules_isEquivalence_general hDM U
    Nonempty (DerivedCategory.Q.obj
        ((sheafCochainDual ((structureSheafCommRing X.toSchPseudofunctor).over U)).obj
          (op (((Stack.normalChartSliceModules hDM U).asEquivalence.inverse.mapHomologicalComplex
            (ComplexShape.up ℤ)).obj Pres))) ≅
      DerivedCategory.Q.obj
        (((Stack.normalChartSliceModules hDM U).asEquivalence.inverse.mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
          ((sheafCochainDual
            (structureSheafCommRing (Stack.ofAlgSpace U.V).toSchPseudofunctor)).obj
            (op Pres)))) := by
  haveI := Stack.normalChartSliceModules_isEquivalence_general hDM U
  haveI : (Stack.normalChartSliceModules hDM U).Additive := by
    rw [Stack.normalChartSliceModules_eq_pushforward]
    exact { map_add := by intros; rfl }
  haveI : (Stack.normalChartSliceModules hDM U).asEquivalence.functor.Additive :=
    inferInstanceAs ((Stack.normalChartSliceModules hDM U).Additive)
  haveI : (Stack.normalChartSliceModules hDM U).asEquivalence.inverse.Additive :=
    CategoryTheory.Equivalence.inverse_additive _
  haveI : PreservesFiniteLimits (Stack.normalChartSliceModules hDM U) := inferInstance
  haveI : PreservesFiniteColimits (Stack.normalChartSliceModules hDM U) := inferInstance
  haveI : PreservesFiniteLimits
      (Stack.normalChartSliceModules hDM U).asEquivalence.inverse := inferInstance
  haveI : PreservesFiniteColimits
      (Stack.normalChartSliceModules hDM U).asEquivalence.inverse := inferInstance
  let R_U := (structureSheafCommRing X.toSchPseudofunctor).over U
  let R_W := structureSheafCommRing (Stack.ofAlgSpace U.V).toSchPseudofunctor
  let NSf := Stack.normalChartSliceModules hDM U
  let NSinv := NSf.asEquivalence.inverse
  let φ := HodgeAtoms.Stack.sliceChartRingedMorphism hDM U
  let pullφ := Sheaf.modulePullback R_U R_W φ
  haveI : pullφ.Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R_U R_W φ).choose
  haveI : Limits.HasPullbacks (Stack.AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    HodgeAtoms.Stack.etaleSite_hasPullbacks _
  let P_U : CochainComplex (SheafOfModules.{1} (ringCatSheaf R_U)) ℤ :=
    (NSinv.mapHomologicalComplex (ComplexShape.up ℤ)).obj Pres
  have hP_Uz : ∀ i : ℤ, i < -1 ∨ 0 < i → Limits.IsZero (P_U.X i) := by
    intro i hi
    change Limits.IsZero (NSinv.obj (Pres.X i))
    exact NSinv.map_isZero (hPzero i (by omega) (by omega))
  have hP_Uflf : ∀ i : ℤ, -1 ≤ i → i ≤ 0 →
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf R_U) (P_U.X i) := by
    intro i hi1 hi0
    exact normalChartSliceModules_inverse_isFiniteLocallyFree hDM U (Pres.X i)
      (hPflf i (by omega))
  have hNSiso : (NSf.mapHomologicalComplex (ComplexShape.up ℤ)).obj P_U ≅ Pres :=
    (Functor.mapHomologicalComplexCompIso NSf.asEquivalence.counitIso
        (ComplexShape.up ℤ)).app Pres ≪≫
      (Functor.mapHomologicalComplexIdIso _ _).app Pres
  have hpull := (pullback_sheafCochainDual_derived_iso R_U R_W φ P_U (-1) 0
    hP_Uz hP_Uflf).some
  have hD1 : NSf.mapDerivedCategory.obj
        (DerivedCategory.Q.obj ((sheafCochainDual R_U).obj (op P_U))) ≅
      DerivedCategory.Q.obj
        ((NSf.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((sheafCochainDual R_U).obj (op P_U))) :=
    NSf.mapDerivedCategoryFactors.app _
  have hD2 : DerivedCategory.Q.obj
        ((NSf.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((sheafCochainDual R_U).obj (op P_U))) ≅
      DerivedCategory.Q.obj
        ((pullφ.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((sheafCochainDual R_U).obj (op P_U))) :=
    DerivedCategory.Q.mapIso ((NatIso.mapHomologicalComplex
      (HodgeAtoms.Stack.IntegralSubstack.sliceChartModulePullbackIso hDM U).some.symm
      (ComplexShape.up ℤ)).app _)
  have hD6 : DerivedCategory.Q.obj ((sheafCochainDual R_W).obj
        (op ((pullφ.mapHomologicalComplex (ComplexShape.up ℤ)).obj P_U))) ≅
      DerivedCategory.Q.obj ((sheafCochainDual R_W).obj
        (op ((NSf.mapHomologicalComplex (ComplexShape.up ℤ)).obj P_U))) :=
    DerivedCategory.Q.mapIso (((sheafCochainDual R_W).mapIso
      ((NatIso.mapHomologicalComplex
        (HodgeAtoms.Stack.IntegralSubstack.sliceChartModulePullbackIso hDM U).some
        (ComplexShape.up ℤ)).app P_U).op).symm)
  have hD7 : DerivedCategory.Q.obj ((sheafCochainDual R_W).obj
        (op ((NSf.mapHomologicalComplex (ComplexShape.up ℤ)).obj P_U))) ≅
      DerivedCategory.Q.obj ((sheafCochainDual R_W).obj (op Pres)) :=
    DerivedCategory.Q.mapIso
      (((sheafCochainDual R_W).mapIso hNSiso.op).symm)
  have hA : NSf.mapDerivedCategory.obj
        (DerivedCategory.Q.obj ((sheafCochainDual R_U).obj (op P_U))) ≅
      DerivedCategory.Q.obj ((sheafCochainDual R_W).obj (op Pres)) :=
    hD1 ≪≫ hD2 ≪≫ hpull ≪≫ hD6 ≪≫ hD7
  have e3 : NSinv.mapDerivedCategory.obj
        (NSf.mapDerivedCategory.obj
          (DerivedCategory.Q.obj ((sheafCochainDual R_U).obj (op P_U)))) ≅
      DerivedCategory.Q.obj ((sheafCochainDual R_U).obj (op P_U)) :=
    NSinv.mapDerivedCategory.mapIso hD1 ≪≫
      NSinv.mapDerivedCategoryFactors.app _ ≪≫
      DerivedCategory.Q.mapIso
        ((Functor.mapHomologicalComplexCompIso
            NSf.asEquivalence.unitIso.symm (ComplexShape.up ℤ)).app _ ≪≫
          (Functor.mapHomologicalComplexIdIso _ _).app _)
  exact ⟨e3.symm ≪≫ NSinv.mapDerivedCategory.mapIso hA ≪≫
    NSinv.mapDerivedCategoryFactors.app _⟩

end HodgeAtoms
