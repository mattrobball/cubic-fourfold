module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts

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

/-- The canonical small étale cotangent augmentation is compatible with restriction
along source and target open subschemes. -/
@[blueprint "smooth_etale_cotangent_comparison.augmentation_is_iso.locality.restriction"]
theorem smoothEtaleCotangentAugmentation_openRestriction_isIso
    (U : B.Opens) (V : Y.Opens) (e : V ≤ p ⁻¹ᵁ U)
    (hVdm : IsDeligneMumford (schemeStack V.toScheme))
    (hUdm : IsDeligneMumford (schemeStack U.toScheme)) :
    ∀ [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack V.toScheme))))],
      IsIso ((dmStackDerivedPullback
        (HodgeAtoms.schemeStackMap V.ι :
          StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y)) hY hVdm).map
        (DerivedCategory.Q.map
          (cotangentDegreeZeroAugmentation_existsUnique
            (Sheaf.RingedToposMorphism.structureMap φ)).choose)) ↔
      IsIso (DerivedCategory.Q.map
        (cotangentDegreeZeroAugmentation_existsUnique
          (Sheaf.RingedToposMorphism.structureMap
            (inducedEtaleRingedToposMorphism
              (HodgeAtoms.schemeStackMap (p.resLE U V e) :
                StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack U.toScheme))
              hUdm hVdm))).choose) := by
  intro instV
  obtain ⟨α, β, hsq⟩ := smoothEtaleCotangentAugmentation_restrictionSquare p hY hB U V e hVdm hUdm
  constructor
  · intro hL
    have hF : IsIso ((dmStackDerivedPullback
        (HodgeAtoms.schemeStackMap V.ι :
          StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y)) hY hVdm).map
        (DerivedCategory.Q.map
          (cotangentDegreeZeroAugmentation_existsUnique
            (Sheaf.RingedToposMorphism.structureMap φ)).choose)) := hL
    have hm : DerivedCategory.Q.map
          (cotangentDegreeZeroAugmentation_existsUnique
            (Sheaf.RingedToposMorphism.structureMap
              (inducedEtaleRingedToposMorphism
                (HodgeAtoms.schemeStackMap (p.resLE U V e) :
                  StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack U.toScheme))
                hUdm hVdm))).choose =
        α.inv ≫ ((dmStackDerivedPullback
          (HodgeAtoms.schemeStackMap V.ι :
            StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y)) hY hVdm).map
          (DerivedCategory.Q.map
            (cotangentDegreeZeroAugmentation_existsUnique
              (Sheaf.RingedToposMorphism.structureMap φ)).choose)) ≫ β.hom := by
      rw [← hsq]
      simp only [Iso.inv_hom_id_assoc]
    rw [hm]
    haveI : IsIso α.inv := α.isIso_inv
    haveI : IsIso ((dmStackDerivedPullback
        (HodgeAtoms.schemeStackMap V.ι :
          StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y)) hY hVdm).map
        (DerivedCategory.Q.map
          (cotangentDegreeZeroAugmentation_existsUnique
            (Sheaf.RingedToposMorphism.structureMap φ)).choose)) := hF
    haveI : IsIso β.hom := β.isIso_hom
    infer_instance
  · intro hR
    have hm : (dmStackDerivedPullback
          (HodgeAtoms.schemeStackMap V.ι :
            StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y)) hY hVdm).map
          (DerivedCategory.Q.map
            (cotangentDegreeZeroAugmentation_existsUnique
              (Sheaf.RingedToposMorphism.structureMap φ)).choose) =
        α.hom ≫ (DerivedCategory.Q.map
          (cotangentDegreeZeroAugmentation_existsUnique
            (Sheaf.RingedToposMorphism.structureMap
              (inducedEtaleRingedToposMorphism
                (HodgeAtoms.schemeStackMap (p.resLE U V e) :
                  StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack U.toScheme))
                hUdm hVdm))).choose) ≫ β.inv := by
      rw [← Category.assoc, hsq]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hm]
    haveI : IsIso α.hom := α.isIso_hom
    haveI : IsIso (DerivedCategory.Q.map
          (cotangentDegreeZeroAugmentation_existsUnique
            (Sheaf.RingedToposMorphism.structureMap
              (inducedEtaleRingedToposMorphism
                (HodgeAtoms.schemeStackMap (p.resLE U V e) :
                  StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack U.toScheme))
                hUdm hVdm))).choose) := hR
    haveI : IsIso β.inv := β.isIso_inv
    infer_instance

end HodgeAtoms.Stack
