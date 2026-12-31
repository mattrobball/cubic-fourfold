module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_open_cover.open_cover_modulePullback_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_open_cover.open_cover_derived_homology_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_open_cover.open_cover_detects_isIso
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry HodgeAtoms TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

local notation "EtaleRing" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

/-- A morphism in the small étale derived category is an isomorphism if its derived
pullbacks to an open cover of the source scheme are isomorphisms. -/
@[blueprint "smooth_etale_cotangent_comparison.augmentation_is_iso.locality.open_cover"]
theorem dmEtaleDerivedIsIso_ofOpenCover
    {Y : Scheme.{u}} (hY : IsDeligneMumford (schemeStack Y))
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack Y))))]
    {ι : Type*} (V : ι → Y.Opens)
    (hCover : ∀ y : Y, ∃ i, y ∈ V i)
    (hVdm : ∀ i, IsDeligneMumford (schemeStack (V i).toScheme))
    {A B : DerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack Y))))}
    (f : A ⟶ B)
    (hLocal : ∀ i,
      ∀ [HasDerivedCategory.{u + 1}
        (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack (V i).toScheme))))],
      IsIso ((dmStackDerivedPullback
        (HodgeAtoms.schemeStackMap ((V i).ι) :
          StackInGroupoids.Hom (schemeStack (V i).toScheme) (schemeStack Y))
        hY (hVdm i)).map f)) :
    IsIso f := by
  classical
  rw [DerivedCategory.isIso_iff]
  intro n
  refine isIso_of_modulePullback_openCover hY V hCover hVdm _ (fun i => ?_)
  letI : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1}
        (ringCatSheaf (EtaleRing (schemeStack (V i).toScheme)))) :=
    HodgeAtoms.Stack.smallEtaleHasDerivedCategory (schemeStack (V i).toScheme)
  have hLF := hLocal i
  rw [DerivedCategory.isIso_iff] at hLF
  have hex := dmEtaleOpenImmersionModulePullback_exact hY (hVdm i)
  letI := hex.1
  letI := hex.2
  letI : (Sheaf.modulePullback (EtaleRing (schemeStack Y))
      (EtaleRing (schemeStack (V i).toScheme))
      (inducedEtaleRingedToposMorphism
        (HodgeAtoms.schemeStackMap ((V i).ι) :
          StackInGroupoids.Hom (schemeStack (V i).toScheme) (schemeStack Y)) hY (hVdm i))).Additive :=
    Classical.choose (Sheaf.modulePullback_preserves_kflat_and_quasi_iso
      (EtaleRing (schemeStack Y)) (EtaleRing (schemeStack (V i).toScheme))
      (inducedEtaleRingedToposMorphism
        (HodgeAtoms.schemeStackMap ((V i).ι) :
          StackInGroupoids.Hom (schemeStack (V i).toScheme) (schemeStack Y)) hY (hVdm i)))
  exact (Sheaf.ringedToposTotalLeftPullback_isIso_iff_homology
    (EtaleRing (schemeStack Y)) (EtaleRing (schemeStack (V i).toScheme))
    (inducedEtaleRingedToposMorphism
      (HodgeAtoms.schemeStackMap ((V i).ι) :
        StackInGroupoids.Hom (schemeStack (V i).toScheme) (schemeStack Y)) hY (hVdm i))
    f n).mp (hLF n)

end HodgeAtoms.Stack
