module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_chart_slice_inverse_image_restriction
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.etale_chart_slice_ringed_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack
open CategoryTheory.Sheaf

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The module pullback along a representable étale scheme chart is, as a functor, the
restriction of modules to the étale slice over the chart followed by the canonical
slice-module transport to the small étale site of the chart scheme, at arbitrary
universe `u`. -/
theorem etaleSchemeChartPullbackSliceIsoGeneral
    {S : StackInGroupoids.{u}} (hS : IsDeligneMumford S)
    {T : Scheme.{u}} (g : StackInGroupoids.Hom (schemeStack T) S)
    (het : IsRepresentableWith (HoldsViaSome @Etale) g) :
    Nonempty
      (Sheaf.modulePullback (structureSheafCommRing S.toSchPseudofunctor)
          (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism g hS (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T))) ≅
        SheafOfModules.overFunctor
            (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))
            { V := AlgSpace.ofScheme.obj T, v := g, isEtale := het } ⋙
          normalChartSliceModules hS
            { V := AlgSpace.ofScheme.obj T, v := g, isEtale := het }) := by
  have hDense : (sliceChartFunctor hS { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T, v := g, isEtale := het }).IsDenseSubsite
      (etaleTopology (ofAlgSpace (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T)).toSchPseudofunctor)
      ((etaleTopology S.toSchPseudofunctor).over { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T, v := g, isEtale := het }) :=
    sliceChartDense hS { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T, v := g, isEtale := het }
  obtain ⟨e⟩ := chartEtaleSliceInverseImageRestriction hS g het
  obtain ⟨rEt, vA, sq, hA, hv⟩ :=
    chartEtaleSliceRingedFactor hS g het hDense e
  obtain ⟨hA⟩ := hA
  obtain ⟨hv⟩ := hv
  have key : Sheaf.modulePullback (structureSheafCommRing S.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism g hS (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T))) ≅
      SheafOfModules.overFunctor
          (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))
        { V := AlgSpace.ofScheme.obj T, v := g, isEtale := het } ⋙
      normalChartSliceModules hS
        { V := AlgSpace.ofScheme.obj T, v := g, isEtale := het } :=
    Sheaf.modulePullbackTwoIso (R := structureSheafCommRing S.toSchPseudofunctor)
      (S := structureSheafCommRing (schemeStack T).toSchPseudofunctor) sq ≪≫
    Sheaf.modulePullbackCompIso (R := structureSheafCommRing S.toSchPseudofunctor)
      (S := (structureSheafCommRing S.toSchPseudofunctor).over { V := AlgSpace.ofScheme.obj T, v := g, isEtale := het })
      (T := structureSheafCommRing (schemeStack T).toSchPseudofunctor) rEt vA ≪≫
    Functor.isoWhiskerRight hA (Sheaf.modulePullback
      ((structureSheafCommRing S.toSchPseudofunctor).over { V := AlgSpace.ofScheme.obj T, v := g, isEtale := het })
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor) vA) ≪≫
    Functor.isoWhiskerLeft
      (SheafOfModules.overFunctor
          (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))
        { V := AlgSpace.ofScheme.obj T, v := g, isEtale := het }) hv
  exact ⟨key⟩

end HodgeAtoms
