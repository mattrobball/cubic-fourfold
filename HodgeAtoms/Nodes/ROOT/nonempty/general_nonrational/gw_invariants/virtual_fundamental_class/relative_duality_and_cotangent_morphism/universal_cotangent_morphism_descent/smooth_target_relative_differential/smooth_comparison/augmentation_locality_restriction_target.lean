module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_target_module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_target_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison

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

/-- Derived pullback of the degree-zero relative differential sheaf of `p`
to `V` agrees with that of the restricted map. -/
@[blueprint "smooth_etale_cotangent_augmentation_locality_restriction_target"]
theorem smoothEtaleCotangentAugmentation_restrictionTargetIso
    (U : B.Opens) (V : Y.Opens) (e : V ≤ p ⁻¹ᵁ U)
    (hVdm : IsDeligneMumford (schemeStack V.toScheme))
    (hUdm : IsDeligneMumford (schemeStack U.toScheme))
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack V.toScheme))))] :
    Nonempty ((dmStackDerivedPullback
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
              hUdm hVdm)))))) := by
  obtain ⟨emod⟩ := smoothEtaleCotangentAugmentation_restrictionTargetModuleIso
    p hY hB U V e hVdm hUdm
  let L := dmStackDerivedPullback
        (HodgeAtoms.schemeStackMap V.ι :
          StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y)) hY hVdm
  let Ω := Sigma.fst (sheafDifferentialPair.{u + 1}
    (Sheaf.RingedToposMorphism.structureMap φ))
  let Ω' := Sigma.fst (sheafDifferentialPair.{u + 1}
    (Sheaf.RingedToposMorphism.structureMap
      (inducedEtaleRingedToposMorphism
        (HodgeAtoms.schemeStackMap (p.resLE U V e) :
          StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack U.toScheme))
        hUdm hVdm)))
  have hc : IsIso (ringedToposSinglePullbackComparison
      (inducedEtaleRingedToposMorphism
        (HodgeAtoms.schemeStackMap V.ι :
          StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y)) hY hVdm) 0 Ω) :=
    smoothEtaleCotangentAugmentation_restrictionTargetSingleIso p hY hB V hVdm
  exact ⟨L.mapIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).symm.app Ω) ≪≫
    @asIso _ _ _ _ _ hc ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso emod ≪≫
    (DerivedCategory.singleFunctorIsoCompQ _ 0).app Ω'⟩

end HodgeAtoms.Stack
