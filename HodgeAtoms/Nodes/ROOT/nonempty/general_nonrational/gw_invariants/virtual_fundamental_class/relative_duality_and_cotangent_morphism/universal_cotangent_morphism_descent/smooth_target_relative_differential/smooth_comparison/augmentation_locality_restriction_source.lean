module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_open_cover.open_cover_detects_isIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_pullback_single_comparison_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_target_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.representable_flat_induces_ringed_topos_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_source.cotangentComplexSiteTransportIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_source.cotangentChartSliceRestrictedIso

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry HodgeAtoms TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

universe u

local notation "EtaleRing" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

variable {Y B : Scheme.{u}} (p : Y ⟶ B)
variable (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
variable [HasDerivedCategory.{u + 1}
  (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack Y))))]

local notation "φ" => inducedEtaleRingedToposMorphism
  (HodgeAtoms.schemeStackMap p : StackInGroupoids.Hom (schemeStack Y) (schemeStack B)) hB hY

set_option backward.isDefEq.respectTransparency false in
/-- Derived pullback of the small étale cotangent complex of `p` to `V`
agrees with the cotangent complex of the restricted map. -/
@[blueprint "smooth_etale_cotangent_augmentation_locality_restriction_source"]
theorem smoothEtaleCotangentAugmentation_restrictionSourceIso
    (U : B.Opens) (V : Y.Opens) (e : V ≤ p ⁻¹ᵁ U)
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack V.toScheme))))] :
    Nonempty ((dmStackDerivedPullback
        (HodgeAtoms.schemeStackMap V.ι :
          StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y)) hY
          (schemeStack_isDeligneMumford V.toScheme)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1}
          (Sheaf.RingedToposMorphism.structureMap φ))) ≅
      DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1}
        (Sheaf.RingedToposMorphism.structureMap
          (inducedEtaleRingedToposMorphism
            (HodgeAtoms.schemeStackMap (p.resLE U V e) :
              StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack U.toScheme))
            (schemeStack_isDeligneMumford U.toScheme)
            (schemeStack_isDeligneMumford V.toScheme))))) := by
  classical
  let hVdm := schemeStack_isDeligneMumford V.toScheme
  let ηV := inducedEtaleRingedToposMorphism
    (HodgeAtoms.schemeStackMap V.ι :
      StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y)) hY hVdm
  let Cφ := cotangentCochainComplexOfSheafMap.{u + 1}
    (Sheaf.RingedToposMorphism.structureMap φ)
  let ZV := schemeEtaleObj Y V.ι
  let φslice := ((Over.forget ZV).sheafPushforwardContinuous CommRingCat.{u + 1}
      ((etaleTopology (schemeStack Y).toSchPseudofunctor).over ZV)
      (etaleTopology (schemeStack Y).toSchPseudofunctor)).map
    (Sheaf.RingedToposMorphism.structureMap φ)
  letI := sliceChartDense hY ZV
  let bV := normalChartSliceStructureIso hY ZV
  let αV := ((sliceChartFunctor hY ZV).sheafPushforwardContinuous CommRingCat.{u + 1}
      (etaleTopology (ofAlgSpace ZV.V).toSchPseudofunctor)
      ((etaleTopology (schemeStack Y).toSchPseudofunctor).over ZV)).map φslice ≫ bV.hom
  -- The derived pullback is the total left derived module pullback along `ηV`.
  have hL : dmStackDerivedPullback
        (HodgeAtoms.schemeStackMap V.ι :
          StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y)) hY hVdm =
      Sheaf.ringedToposTotalLeftPullback _ _ ηV :=
    dmStackDerivedPullback_eq _ hY hVdm
  rw [hL]
  -- Flatness of the open restriction identifies derived pullback with degreewise pullback.
  have hRep := HodgeAtoms.Stack.schemeStackMap_representableFlat V.ι
  have hFlat := HodgeAtoms.Stack.representableFlat_induces_ringedToposFlat
    (HodgeAtoms.schemeStackMap V.ι) hY hVdm hRep
  let α := (sheafCompose _ (forget₂ CommRingCat RingCat.{u + 1})).map ηV.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1} _).inv.app
      (ringCatSheaf (EtaleRing (schemeStack V.toScheme)))
  haveI : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _) α.hom)
  haveI : (SheafOfModules.pushforward.{u + 1} (F := 𝟭 _) (J := _) (K := _) α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{u + 1}
      (F := 𝟭 _) (J := _) (K := _) α).isRightAdjoint
  have hExact := (Sheaf.modulePullback_preserves_flat _ _ ηV).2 hFlat
  have hcmp : IsIso ((Sheaf.ringedToposPullbackCochainComparison _ _ ηV).app Cφ) :=
    relativeCechPullbackSingleComparisonIso _ _ ηV hExact.1 hExact.2 Cφ
  -- Degreewise module pullback along the open is slice restriction then chart transport.
  obtain ⟨eMT⟩ := modulePullback_open_sliceTransport hY V hVdm
  -- Slice transport of the cotangent complex.
  obtain ⟨eSlice⟩ := cotangentCochainComplexOfSheafMap_siteTransportIso
    (Over.forget ZV) (Sheaf.RingedToposMorphism.structureMap φ) φslice (𝟙 _) (𝟙 _)
    (by simp [φslice])
  have hring1 : (sheafCompose ((etaleTopology (schemeStack Y).toSchPseudofunctor).over ZV) (forget₂ CommRingCat RingCat.{u + 1})).map
        (inv (𝟙 (((etaleTopology (schemeStack Y).toSchPseudofunctor).overPullback CommRingCat.{u + 1} ZV).obj
          (EtaleRing (schemeStack Y))))) = 𝟙 _ := by simp
  have eOver : SheafOfModules.overFunctor (ringCatSheaf (EtaleRing (schemeStack Y))) ZV ≅
      SheafOfModules.pushforward (F := Over.forget ZV)
        ((sheafCompose ((etaleTopology (schemeStack Y).toSchPseudofunctor).over ZV) (forget₂ CommRingCat RingCat.{u + 1})).map
          (inv (𝟙 (((etaleTopology (schemeStack Y).toSchPseudofunctor).overPullback CommRingCat.{u + 1} ZV).obj
            (EtaleRing (schemeStack Y)))))) :=
    SheafOfModules.pushforwardCongr hring1.symm
  -- Chart transport of the cotangent complex.
  letI := sliceChartDense hY ZV
  obtain ⟨eChart⟩ := cotangentCochainComplexOfSheafMap_siteTransportIso
    (sliceChartFunctor hY ZV) φslice αV (𝟙 _) bV.hom (by simp [αV])
  have eChartFun : normalChartSliceModules hY ZV ≅
      SheafOfModules.pushforward (F := sliceChartFunctor hY ZV)
        ((sheafCompose (etaleTopology (ofAlgSpace ZV.V).toSchPseudofunctor)
          (forget₂ CommRingCat RingCat.{u + 1})).map (inv bV.hom)) :=
    SheafOfModules.pushforwardCongr (by rw [CategoryTheory.IsIso.inv_eq_of_hom_inv_id bV.hom_inv_id])
  -- Identification with the cotangent complex of the restricted morphism.
  obtain ⟨eRest⟩ := cotangentChartSlice_restrictedIso p hY hB U V e
  haveI : (Sheaf.modulePullback _ _ ηV).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ ηV).choose
  haveI : (normalChartSliceModules hY ZV).Additive := by
    delta normalChartSliceModules
    infer_instance
  haveI : (SheafOfModules.overFunctor (ringCatSheaf (EtaleRing (schemeStack Y))) ZV).Additive := by
    delta SheafOfModules.overFunctor
    infer_instance
  refine ⟨?_⟩
  calc (Sheaf.ringedToposTotalLeftPullback _ _ ηV).obj (DerivedCategory.Q.obj Cφ)
      ≅ DerivedCategory.Q.obj
          (((Sheaf.modulePullback _ _ ηV).mapHomologicalComplex (ComplexShape.up ℤ)).obj Cφ) :=
        asIso ((Sheaf.ringedToposPullbackCochainComparison _ _ ηV).app Cφ)
    _ ≅ DerivedCategory.Q.obj
          ((((SheafOfModules.overFunctor (ringCatSheaf (EtaleRing (schemeStack Y))) ZV) ⋙
            normalChartSliceModules hY ZV).mapHomologicalComplex (ComplexShape.up ℤ)).obj Cφ) :=
        DerivedCategory.Q.mapIso ((NatIso.mapHomologicalComplex eMT _).app Cφ)
    _ ≅ DerivedCategory.Q.obj
          (((normalChartSliceModules hY ZV).mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (((SheafOfModules.overFunctor (ringCatSheaf (EtaleRing (schemeStack Y))) ZV).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj Cφ)) :=
        DerivedCategory.Q.mapIso
          ((Functor.mapHomologicalComplexCompIso (Iso.refl _) _).symm.app Cφ)
    _ ≅ DerivedCategory.Q.obj
          (((normalChartSliceModules hY ZV).mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (cotangentCochainComplexOfSheafMap.{u + 1} φslice)) :=
        DerivedCategory.Q.mapIso
          (((normalChartSliceModules hY ZV).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
            ((NatIso.mapHomologicalComplex eOver _).app Cφ ≪≫ eSlice))
    _ ≅ DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} αV) :=
        DerivedCategory.Q.mapIso
          ((NatIso.mapHomologicalComplex eChartFun _).app _ ≪≫ eChart)
    _ ≅ DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1}
          (Sheaf.RingedToposMorphism.structureMap
            (inducedEtaleRingedToposMorphism
              (HodgeAtoms.schemeStackMap (p.resLE U V e) :
                StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack U.toScheme))
              (schemeStack_isDeligneMumford U.toScheme)
              (schemeStack_isDeligneMumford V.toScheme)))) :=
        DerivedCategory.Q.mapIso eRest

end HodgeAtoms.Stack
