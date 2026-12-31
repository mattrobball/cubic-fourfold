module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_chart_slice_projection
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_chart_slice_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.zariski_lifted_structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)

/-- The ringed-topos factorization of a representable étale chart through its slice: given the
identification of the inverse image of the induced geometric morphism with precomposition along
the composite chart functor, there are a slice-projection ringed-topos morphism of the slice
over the chart object and a slice-transport ringed-topos morphism to the small étale site of
the chart scheme such that the slice projection followed by the slice transport is isomorphic,
as a ringed-topos morphism, to the induced étale ringed-topos morphism of the chart. The module
pullback along the slice projection is the restriction of modules to the slice, and the module
pullback along the slice transport is the canonical slice-module transport of the chart. -/
@[blueprint "stack_projective_bundle_etale_chart_slice_ringed_factor"]
theorem chartEtaleSliceRingedFactor {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y)
    (hx : IsRepresentableWith (HoldsViaSome @Etale) x)
    (hDense : (sliceChartFunctor hY { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T, v := x, isEtale := hx }).IsDenseSubsite
      (etaleTopology (ofAlgSpace (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T)).toSchPseudofunctor)
      ((etaleTopology Y.toSchPseudofunctor).over { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T, v := x, isEtale := hx }))
    (e : (inducedEtaleGeometricMorphism x hY (schemeStack_isDeligneMumford T)).L ≅
      ((Over.forget { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T, v := x, isEtale := hx }).sheafPushforwardContinuous (Type (u + 1))
          ((etaleTopology Y.toSchPseudofunctor).over { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T, v := x, isEtale := hx })
          (etaleTopology Y.toSchPseudofunctor)) ⋙
        (sliceChartFunctor hY { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T, v := x, isEtale := hx }).sheafPushforwardContinuous (Type (u + 1))
          (etaleTopology (ofAlgSpace (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T)).toSchPseudofunctor)
          ((etaleTopology Y.toSchPseudofunctor).over { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T, v := x, isEtale := hx })) :
    let Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
      { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T
        v := x
        isEtale := hx }
    let R := structureSheafCommRing Y.toSchPseudofunctor
    let S := structureSheafCommRing (schemeStack T).toSchPseudofunctor
    let η := inducedEtaleRingedToposMorphism x hY (schemeStack_isDeligneMumford T)
    ∃ (rEt : Sheaf.RingedToposMorphism R (R.over Z))
      (vA : Sheaf.RingedToposMorphism (R.over Z) S)
      (sq : Sheaf.RingedToposMorphism.Iso η (Sheaf.RingedToposMorphism.comp rEt vA))
      (hA : Nonempty (Sheaf.modulePullback R (R.over Z) rEt ≅
        SheafOfModules.overFunctor (ringCatSheaf R) Z)),
      Nonempty (Sheaf.modulePullback (R.over Z) S vA ≅ normalChartSliceModules hY Z) := by
  obtain ⟨rEt, eEt, hStructure, hMod⟩ := chartEtaleSliceProjection x hx
  have eComposite := e ≪≫ Functor.isoWhiskerRight eEt.symm _
  obtain ⟨vA, sq, _, hModB⟩ :=
    chartEtaleSliceTransport hY x hx hDense rEt eEt eComposite hStructure hMod
  exact ⟨rEt, vA, sq, hMod, hModB⟩

end HodgeAtoms.Stack
