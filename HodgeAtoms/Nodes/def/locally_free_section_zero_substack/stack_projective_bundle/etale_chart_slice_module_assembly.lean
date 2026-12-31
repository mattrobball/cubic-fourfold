module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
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

set_option backward.isDefEq.respectTransparency false in
/-- Assembling the ordinary module pullback along a representable étale chart from the
ringed-topos factorization through the slice: the module pullback along the chart is the
module pullback along the slice projection (the restriction to the slice) followed by the
module pullback along the slice transport (the canonical slice-module transport). -/
@[blueprint "stack_projective_bundle_etale_chart_slice_module_assembly"]
theorem chartEtaleSliceModuleAssembly {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y)
    (hx : IsRepresentableWith (HoldsViaSome @Etale) x)
    (rEt : Sheaf.RingedToposMorphism (structureSheafCommRing Y.toSchPseudofunctor)
      ((structureSheafCommRing Y.toSchPseudofunctor).over { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T, v := x, isEtale := hx }))
    (vA : Sheaf.RingedToposMorphism ((structureSheafCommRing Y.toSchPseudofunctor).over { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T, v := x, isEtale := hx })
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor))
    (sq : Sheaf.RingedToposMorphism.Iso (inducedEtaleRingedToposMorphism x hY (schemeStack_isDeligneMumford T))
      (Sheaf.RingedToposMorphism.comp rEt vA))
    (hA : Nonempty (Sheaf.modulePullback (structureSheafCommRing Y.toSchPseudofunctor)
        ((structureSheafCommRing Y.toSchPseudofunctor).over { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T, v := x, isEtale := hx }) rEt ≅
      SheafOfModules.overFunctor (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T, v := x, isEtale := hx }))
    (hv : Nonempty (Sheaf.modulePullback
        ((structureSheafCommRing Y.toSchPseudofunctor).over { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T, v := x, isEtale := hx })
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor) vA ≅
      normalChartSliceModules hY { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T, v := x, isEtale := hx }))
    (M'' : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))) :
    Nonempty ((Sheaf.modulePullback (structureSheafCommRing Y.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism x hY (schemeStack_isDeligneMumford T))).obj M'' ≅
      (normalChartSliceModules hY { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T, v := x, isEtale := hx }).obj
        ((SheafOfModules.overFunctor (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T, v := x, isEtale := hx }).obj M'')) := by
  obtain ⟨hA⟩ := hA
  obtain ⟨hv⟩ := hv
  have key : Sheaf.modulePullback (structureSheafCommRing Y.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism x hY (schemeStack_isDeligneMumford T)) ≅
      SheafOfModules.overFunctor (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))
        { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T, v := x, isEtale := hx } ⋙
      normalChartSliceModules hY
        { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T, v := x, isEtale := hx } :=
    Sheaf.modulePullbackTwoIso (R := structureSheafCommRing Y.toSchPseudofunctor)
      (S := structureSheafCommRing (schemeStack T).toSchPseudofunctor) sq ≪≫
    Sheaf.modulePullbackCompIso (R := structureSheafCommRing Y.toSchPseudofunctor)
      (S := (structureSheafCommRing Y.toSchPseudofunctor).over { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T, v := x, isEtale := hx })
      (T := structureSheafCommRing (schemeStack T).toSchPseudofunctor) rEt vA ≪≫
    Functor.isoWhiskerRight hA (Sheaf.modulePullback
      ((structureSheafCommRing Y.toSchPseudofunctor).over { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T, v := x, isEtale := hx })
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor) vA) ≪≫
    Functor.isoWhiskerLeft
      (SheafOfModules.overFunctor (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))
        { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T, v := x, isEtale := hx }) hv
  exact ⟨key.app M''⟩

end HodgeAtoms.Stack
