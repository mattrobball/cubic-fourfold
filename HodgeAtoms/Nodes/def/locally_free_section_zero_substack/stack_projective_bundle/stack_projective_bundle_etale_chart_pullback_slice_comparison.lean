module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_chart_slice_inverse_image_restriction
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_chart_slice_ringed_factor
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_chart_slice_module_assembly
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.zariski_lifted_structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
  (F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))

/-- The module pullback along the chart is the module obtained by restricting to its étale
slice and transporting that slice module to the small étale site of the chart. -/
@[blueprint "stack_projective_bundle_etale_chart_pullback_slice_comparison"]
theorem projectiveBundleTestEtalePullback_sliceComparison {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y)
    (hx : IsRepresentableWith (HoldsViaSome @Etale) x) :
    let Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
      { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T
        v := x
        isEtale := hx }
    Nonempty
      (projectiveBundleTestEtalePullback hY F x ≅
        (normalChartSliceModules hY Z).obj
          ((SheafOfModules.overFunctor (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))
              Z).obj
            ((SheafOfModules.restrictScalars
              (structureSheafComparison Y).hom).obj F))) := by
  have hDense : (sliceChartFunctor hY { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T, v := x, isEtale := hx }).IsDenseSubsite
      (etaleTopology (ofAlgSpace (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T)).toSchPseudofunctor)
      ((etaleTopology Y.toSchPseudofunctor).over { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T, v := x, isEtale := hx }) :=
    sliceChartDense hY { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T, v := x, isEtale := hx }
  obtain ⟨e⟩ := chartEtaleSliceInverseImageRestriction hY x hx
  obtain ⟨rEt, vA, sq, hA, hv⟩ :=
    chartEtaleSliceRingedFactor hY x hx hDense e
  obtain ⟨e'⟩ := chartEtaleSliceModuleAssembly hY x hx rEt vA sq hA hv
    ((SheafOfModules.restrictScalars
      (structureSheafComparison Y).hom).obj F)
  exact ⟨projectiveBundleTestEtalePullbackIso hY F x ≪≫ e'⟩

end HodgeAtoms.Stack
