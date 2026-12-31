module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_forward_functor
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_source.cotangentComplexSiteTransportIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_target_ring_compat
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_open_cover.open_cover_detects_isIso_helper

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry HodgeAtoms TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

universe u

variable {Y B : Scheme.{u}} (p : Y ⟶ B)
variable (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))

local notation "φ" => inducedEtaleRingedToposMorphism
  (HodgeAtoms.schemeStackMap p : StackInGroupoids.Hom (schemeStack Y) (schemeStack B)) hB hY

set_option backward.isDefEq.respectTransparency false in
/-- Step of `smooth_etale_cotangent_augmentation_locality_restriction_source`:
slicing the structure map of `φ` at the étale object of `V`, pushing to the
chart site of `V` and composing with the chart structure isomorphism gives a
ring map whose cotangent cochain complex is isomorphic to that of the
restricted morphism `V → U`. -/
@[blueprint "cotangent_chart_slice_restricted_iso"]
theorem cotangentChartSlice_restrictedIso
    (U : B.Opens) (V : Y.Opens) (e : V ≤ p ⁻¹ᵁ U) :
    let F := sliceChartFunctor hY (schemeEtaleObj Y V.ι)
    let JY := etaleTopology (schemeStack Y).toSchPseudofunctor
    let KV := etaleTopology (ofAlgSpace (schemeEtaleObj Y V.ι).V).toSchPseudofunctor
    letI := sliceChartDense hY (schemeEtaleObj Y V.ι)
    let φslice := (JY.overPullback CommRingCat.{u + 1} (schemeEtaleObj Y V.ι)).map
      (Sheaf.RingedToposMorphism.structureMap φ)
    Nonempty (cotangentCochainComplexOfSheafMap.{u + 1}
        (((F.sheafPushforwardContinuous CommRingCat.{u + 1} KV (JY.over (schemeEtaleObj Y V.ι))).map
            φslice) ≫ (normalChartSliceStructureIso hY (schemeEtaleObj Y V.ι)).hom) ≅
      cotangentCochainComplexOfSheafMap.{u + 1}
        (Sheaf.RingedToposMorphism.structureMap
          (inducedEtaleRingedToposMorphism
            (HodgeAtoms.schemeStackMap (p.resLE U V e) :
              StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack U.toScheme))
            (schemeStack_isDeligneMumford U.toScheme)
            (schemeStack_isDeligneMumford V.toScheme)))) := by
  classical
  let ZV := schemeEtaleObj Y V.ι
  let hVdm := schemeStack_isDeligneMumford V.toScheme
  let hUdm := schemeStack_isDeligneMumford U.toScheme
  let ηV := inducedEtaleRingedToposMorphism
    (HodgeAtoms.schemeStackMap V.ι : StackInGroupoids.Hom
      (schemeStack V.toScheme) (schemeStack Y)) hY hVdm
  let φp := inducedEtaleRingedToposMorphism
    (HodgeAtoms.schemeStackMap p : StackInGroupoids.Hom
      (schemeStack Y) (schemeStack B)) hB hY
  let ψ := inducedEtaleRingedToposMorphism
    (HodgeAtoms.schemeStackMap (p.resLE U V e) : StackInGroupoids.Hom
      (schemeStack V.toScheme) (schemeStack U.toScheme)) hUdm hVdm
  let F := sliceChartFunctor hY ZV
  let JY := etaleTopology (schemeStack Y).toSchPseudofunctor
  let KV := etaleTopology (schemeStack V.toScheme).toSchPseudofunctor
  letI : F.IsDenseSubsite KV (JY.over ZV) := sliceChartDense hY ZV
  let φslice := (JY.overPullback CommRingCat.{u + 1} ZV).map
    φp.structureMap
  let bV := normalChartSliceStructureIso hY ZV
  let αV := ((F.sheafPushforwardContinuous CommRingCat.{u + 1} KV (JY.over ZV)).map
      φslice) ≫ bV.hom
  let A := (F.sheafPushforwardContinuous CommRingCat.{u + 1} KV (JY.over ZV)).obj
    ((JY.overPullback CommRingCat.{u + 1} ZV).obj
      ((Sheaf.ringedInverseImage φp.geometric).obj
        (structureSheafCommRing (schemeStack B).toSchPseudofunctor)))
  let A' := (Sheaf.ringedInverseImage ψ.geometric).obj
    (structureSheafCommRing (schemeStack U.toScheme).toSchPseudofunctor)
  let Acomp := (Sheaf.ringedInverseImage
    (Sheaf.RingedToposMorphism.comp φp ηV).geometric).obj
    (structureSheafCommRing (schemeStack B).toSchPseudofunctor)
  obtain ⟨i, hi⟩ := smoothEtaleCotangentAugmentation_restrictionTargetRingCompat
    p hY hB U V e hVdm hUdm
  let c1 := Sheaf.RingedToposMorphism.inverseImageCompositionComparison
    φp.geometric ηV.geometric
  let X := (Sheaf.ringedInverseImage φp.geometric).obj
    (structureSheafCommRing (schemeStack B).toSchPseudofunctor)
  have hChart : ∃ j : (Sheaf.ringedInverseImage ηV.geometric).obj X ≅ A,
      j.hom ≫ αV = (Sheaf.ringedInverseImage ηV.geometric).map φp.structureMap ≫
        ηV.structureMap := by
    obtain ⟨j, hj⟩ := OpenCoverDetectsIso.openInverseImageSliceMap
      V hY hVdm φp.structureMap
    refine ⟨j, ?_⟩
    simpa [A, αV, φslice, F, JY, KV, bV] using hj
  obtain ⟨j, hj⟩ := hChart
  let sourceIso : Acomp ≅ A := by
    simpa [A, Acomp, Sheaf.RingedToposMorphism.comp] using
      (c1.app (structureSheafCommRing (schemeStack B).toSchPseudofunctor) ≪≫ j)
  have hTop : sourceIso.hom ≫ αV =
      (Sheaf.RingedToposMorphism.comp φp ηV).structureMap := by
    calc
      sourceIso.hom ≫ αV =
          c1.hom.app (structureSheafCommRing (schemeStack B).toSchPseudofunctor) ≫
            (j.hom ≫ αV) := by simp [sourceIso, Category.assoc]
      _ = c1.hom.app (structureSheafCommRing (schemeStack B).toSchPseudofunctor) ≫
          ((Sheaf.ringedInverseImage ηV.geometric).map φp.structureMap ≫
            ηV.structureMap) := by rw [hj]
      _ = (Sheaf.RingedToposMorphism.comp φp ηV).structureMap := rfl
  let a : A ≅ A' := sourceIso.symm.trans i
  have hcomm : αV = a.hom ≫ ψ.structureMap := by
    calc
      αV = sourceIso.inv ≫ (sourceIso.hom ≫ αV) := by simp
      _ = sourceIso.inv ≫ (Sheaf.RingedToposMorphism.comp φp ηV).structureMap := by
        rw [hTop]
      _ = sourceIso.inv ≫ i.hom ≫ ψ.structureMap := by rw [hi]
      _ = a.hom ≫ ψ.structureMap := rfl
  obtain ⟨eChart⟩ := cotangentCochainComplexOfSheafMap_siteTransportIso
    F φslice αV (𝟙 _) bV.hom (by simp [αV])
  obtain ⟨eRest⟩ := cotangentCochainComplexOfSheafMap_siteTransportIso
    F φslice ψ.structureMap a.hom bV.hom (by simpa [αV] using hcomm)
  exact ⟨eChart.symm.trans eRest⟩

end HodgeAtoms.Stack
