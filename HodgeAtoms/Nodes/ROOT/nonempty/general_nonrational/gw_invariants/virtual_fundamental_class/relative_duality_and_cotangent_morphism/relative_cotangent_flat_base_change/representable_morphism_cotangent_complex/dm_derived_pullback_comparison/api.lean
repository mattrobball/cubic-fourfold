module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison

public section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

local notation "EtaleRing" X:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

variable {X Y Z : StackInGroupoids.{u}}
  [HasDerivedCategory.{u + 1}
    (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X)))]
  [HasDerivedCategory.{u + 1}
    (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Y)))]
  [HasDerivedCategory.{u + 1}
    (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Z)))]

attribute [local instance]
  instAdditiveSheafOfModulesAlgebraicSpaceEtaleObjectToSchPseudofunctorEtaleRingCatSheafStructureSheafCommRingModulePullback
  instHasLeftDerivedFunctorHomotopyCategoryIntSheafOfModulesAlgebraicSpaceEtaleObjectToSchPseudofunctorEtaleRingCatSheafStructureSheafCommRingUpDerivedCategoryCompMapHomotopyCategoryModulePullbackQhQuasiIso

local instance (φ : RingedToposMorphism (EtaleRing Y) (EtaleRing Z)) :
    (modulePullback (EtaleRing Y) (EtaleRing Z) φ).Additive :=
  (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso
    (EtaleRing Y) (EtaleRing Z) φ).choose

local instance (φ : RingedToposMorphism (EtaleRing Y) (EtaleRing Z)) :
    Functor.HasLeftDerivedFunctor
      ((modulePullback (EtaleRing Y) (EtaleRing Z) φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
  (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso
    (EtaleRing Y) (EtaleRing Z) φ).choose_spec.2

local instance (φ : RingedToposMorphism (EtaleRing X) (EtaleRing Z)) :
    (modulePullback (EtaleRing X) (EtaleRing Z) φ).Additive :=
  (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso
    (EtaleRing X) (EtaleRing Z) φ).choose

local instance (φ : RingedToposMorphism (EtaleRing X) (EtaleRing Z)) :
    Functor.HasLeftDerivedFunctor
      ((modulePullback (EtaleRing X) (EtaleRing Z) φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
  (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso
    (EtaleRing X) (EtaleRing Z) φ).choose_spec.2

/-- `dmDerivedPullbackCompIso` is the total derived two-morphism comparison selected for
the étale ringed-topos composition isomorphism, followed by the total pullback
composition comparison. -/
theorem dmDerivedPullbackCompIso_eq
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) :
    dmDerivedPullbackCompIso f g hX hY hZ =
      totalPullbackTwoMorphismComparison.{u + 1}
          (etaleRingedToposCompositionIso f g hX hY hZ) ≪≫
        totalPullbackCompositionComparison.{u + 1}
          (inducedEtaleRingedToposMorphism f hX hY)
          (inducedEtaleRingedToposMorphism g hY hZ) := by
  rfl

end HodgeAtoms.Stack
