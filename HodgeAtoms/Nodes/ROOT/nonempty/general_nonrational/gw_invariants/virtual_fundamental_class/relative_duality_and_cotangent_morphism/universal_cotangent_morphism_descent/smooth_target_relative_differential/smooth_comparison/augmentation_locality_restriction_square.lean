module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_space

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry HodgeAtoms TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex
open scoped Pseudofunctor.StrongTrans

universe u

local notation "EtaleRing" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

variable {Y B : Scheme.{u}} (p : Y ⟶ B)
variable (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
variable [HasDerivedCategory.{u + 1}
  (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack Y))))]

local notation "φ" => inducedEtaleRingedToposMorphism
  (HodgeAtoms.schemeStackMap p : StackInGroupoids.Hom (schemeStack Y) (schemeStack B)) hB hY

/-- The degree-zero augmentation square commutes with restriction up
to isomorphisms of its source and target. -/
@[blueprint "smooth_etale_cotangent_augmentation_locality_restriction_square"]
theorem smoothEtaleCotangentAugmentation_restrictionSquare
    (U : B.Opens) (V : Y.Opens) (e : V ≤ p ⁻¹ᵁ U)
    (hVdm : IsDeligneMumford (schemeStack V.toScheme))
    (hUdm : IsDeligneMumford (schemeStack U.toScheme))
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack V.toScheme))))] :
    ∃ (α : (dmStackDerivedPullback
          (HodgeAtoms.schemeStackMap V.ι :
            StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y)) hY hVdm).obj
          (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1}
            (Sheaf.RingedToposMorphism.structureMap φ))) ≅
        DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1}
          (Sheaf.RingedToposMorphism.structureMap
            (inducedEtaleRingedToposMorphism
              (HodgeAtoms.schemeStackMap (p.resLE U V e) :
                StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack U.toScheme))
              hUdm hVdm)))) (β : (dmStackDerivedPullback
          (HodgeAtoms.schemeStackMap V.ι :
            StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y)) hY hVdm).obj
          (DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj
            (Sigma.fst (sheafDifferentialPair.{u + 1}
              (Sheaf.RingedToposMorphism.structureMap φ))))) ≅
        DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj
          (Sigma.fst (sheafDifferentialPair.{u + 1}
            (Sheaf.RingedToposMorphism.structureMap
              (inducedEtaleRingedToposMorphism
                (HodgeAtoms.schemeStackMap (p.resLE U V e) :
                  StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack U.toScheme))
                hUdm hVdm)))))),
      α.hom ≫ DerivedCategory.Q.map
          (cotangentDegreeZeroAugmentation_existsUnique
            (Sheaf.RingedToposMorphism.structureMap
              (inducedEtaleRingedToposMorphism
                (HodgeAtoms.schemeStackMap (p.resLE U V e) :
                  StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack U.toScheme))
                hUdm hVdm))).choose =
        (dmStackDerivedPullback
          (HodgeAtoms.schemeStackMap V.ι :
            StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y)) hY hVdm).map
          (DerivedCategory.Q.map
            (cotangentDegreeZeroAugmentation_existsUnique
              (Sheaf.RingedToposMorphism.structureMap φ)).choose) ≫ β.hom := by
  obtain ⟨Bsite, hSB, hSY, hSV, hSU, FY, hFY, FV, hFV, GY, GV, eY, eV, eYΩ, eVΩ, hp, hq, hsq,
    cV, dV, αlib, hαlib, βlib, hβlib, α, β, hα, hβ, hsquare⟩ :=
    smoothEtaleCotangentAugmentation_restrictionSpaceComparison p U V e
  exact ⟨α, β, hsquare⟩

end HodgeAtoms.Stack
