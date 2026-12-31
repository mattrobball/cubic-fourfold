module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.def.stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_two_morphism_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_composition_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_open_cover.open_cover_detects_isIso_helper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry HodgeAtoms TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

universe u

local notation "EtaleRing" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

variable {Y B : Scheme.{u}} (p : Y ⟶ B)
variable (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))

/-- Ring compatibility for open restriction of the target: the pulled-back
ring map into the structure sheaf of `V` for `p`, along `V.ι`, and the
structure map of the restricted morphism `V → U`, have isomorphic sources
intertwining the two maps. The isomorphism is the composite of the
comparison for the square `V.ι ≫ p = p.resLE ≫ U.ι` of scheme-stack maps,
transported along the composition comparisons of induced ringed-topos
morphisms and the open-inclusion structure-map isomorphism for `U`. -/
@[blueprint "smooth_etale_cotangent_augmentation_locality_restriction_target_ring_compat"]
theorem smoothEtaleCotangentAugmentation_restrictionTargetRingCompat
    (U : B.Opens) (V : Y.Opens) (e : V ≤ p ⁻¹ᵁ U)
    (hVdm : IsDeligneMumford (schemeStack V.toScheme))
    (hUdm : IsDeligneMumford (schemeStack U.toScheme)) :
    ∃ i : ((Sheaf.ringedInverseImage
          ((inducedEtaleRingedToposMorphism (HodgeAtoms.schemeStackMap p) hB hY).comp
            (inducedEtaleRingedToposMorphism (HodgeAtoms.schemeStackMap V.ι) hY hVdm)).geometric).obj
        (EtaleRing (schemeStack B))) ≅
      ((Sheaf.ringedInverseImage
          (inducedEtaleRingedToposMorphism
            (HodgeAtoms.schemeStackMap (p.resLE U V e)) hUdm hVdm).geometric).obj
        (EtaleRing (schemeStack U.toScheme))),
      i.hom ≫ (inducedEtaleRingedToposMorphism
          (HodgeAtoms.schemeStackMap (p.resLE U V e)) hUdm hVdm).structureMap =
        ((inducedEtaleRingedToposMorphism (HodgeAtoms.schemeStackMap p) hB hY).comp
          (inducedEtaleRingedToposMorphism
            (HodgeAtoms.schemeStackMap V.ι) hY hVdm)).structureMap := by
  have hsq : (HodgeAtoms.schemeStackMap V.ι).vcomp (HodgeAtoms.schemeStackMap p) =
      (HodgeAtoms.schemeStackMap (p.resLE U V e)).vcomp
        (HodgeAtoms.schemeStackMap U.ι) := by
    rw [← HodgeAtoms.Stack.schemeStackMap_comp_eq V.ι p,
      ← HodgeAtoms.Stack.schemeStackMap_comp_eq (p.resLE U V e) U.ι,
      AlgebraicGeometry.Scheme.Hom.resLE_comp_ι]
  have e1 := etaleRingedToposCompositionIso (HodgeAtoms.schemeStackMap p)
    (HodgeAtoms.schemeStackMap V.ι) hB hY hVdm
  have e2 := etaleRingedToposCompositionIso (HodgeAtoms.schemeStackMap U.ι)
    (HodgeAtoms.schemeStackMap (p.resLE U V e)) hB hUdm hVdm
  rw [hsq] at e1
  have ecomp := (ringedToposIsoSymm e1).trans e2
  haveI : IsIso (inducedEtaleRingedToposMorphism
      (HodgeAtoms.schemeStackMap U.ι) hB hUdm).structureMap :=
    OpenCoverDetectsIso.isIso_openInducedEtaleRingedToposMorphism_structureMap U hB hUdm
  let i1 := asIso ((Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison
    ecomp.toGeometricIso).hom.app (EtaleRing (schemeStack B)))
  let i2 := asIso ((Sheaf.RingedToposMorphism.inverseImageCompositionComparison
      (inducedEtaleRingedToposMorphism (HodgeAtoms.schemeStackMap U.ι) hB hUdm).geometric
      (inducedEtaleRingedToposMorphism
        (HodgeAtoms.schemeStackMap (p.resLE U V e)) hUdm hVdm).geometric).hom.app
      (EtaleRing (schemeStack B))) ≪≫
    (Sheaf.ringedInverseImage
      (inducedEtaleRingedToposMorphism
        (HodgeAtoms.schemeStackMap (p.resLE U V e)) hUdm hVdm).geometric).mapIso
      (asIso (inducedEtaleRingedToposMorphism
        (HodgeAtoms.schemeStackMap U.ι) hB hUdm).structureMap)
  have hi2 : i2.hom ≫ (inducedEtaleRingedToposMorphism
        (HodgeAtoms.schemeStackMap (p.resLE U V e)) hUdm hVdm).structureMap =
      ((inducedEtaleRingedToposMorphism (HodgeAtoms.schemeStackMap U.ι) hB hUdm).comp
        (inducedEtaleRingedToposMorphism
          (HodgeAtoms.schemeStackMap (p.resLE U V e)) hUdm hVdm)).structureMap := by
    rw [Sheaf.RingedToposMorphism.comp_structureMap]
    simp only [i2, Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Category.assoc]
  refine ⟨i1 ≪≫ i2, ?_⟩
  exact (Category.assoc i1.hom i2.hom _).trans
    ((congrArg (i1.hom ≫ ·) hi2).trans ecomp.structureMap_compat)

end HodgeAtoms.Stack
