module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_object
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_descent_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImageAdjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.finite_locally_free_of_slice_functors
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.cech_augmentation_slice_functors

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "SmallSheaf" X:max =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

local notation "EtaleRing" X:max =>
  ringCatSheaf (SmallSheaf X)

set_option hygiene false in
set_option quotPrecheck false in
/-- The structure sheaf of the total small étale site of the Čech presentation. -/
local notation "CechSheaf" X:max hX:max a:max =>
  SimplicialSpaceEtaleSite.structureSheaf
    (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
        (𝟙 (StackInGroupoids.toSchPseudofunctor X)) (SmoothAtlas.map a))
      (fun n => (relativeCechAlgebraicSpaceModels (IsDeligneMumford.isAlgebraicStack hX)
        (𝟙 (StackInGroupoids.toSchPseudofunctor X))
        (stackIdentity_isRepresentable X) a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels (IsDeligneMumford.isAlgebraicStack hX)
        (𝟙 (StackInGroupoids.toSchPseudofunctor X))
        (stackIdentity_isRepresentable X) a n).1.2))

local notation "CechRing" X:max hX:max a:max =>
  ringCatSheaf (CechSheaf X hX a)
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

/-- Finite local freeness of the degree-zero homology of the total-site cotangent
complex descends along the Čech augmentation to the descended cotangent object on
the small étale site. -/
@[blueprint "smooth_chart_descent_homology_finite_locally_free"]
theorem smoothChartDescentHomologyFiniteLocallyFree
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (A : RelativeDmCotangentPresentation f) (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (CechRing X hX A.source))] :
    let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
    let d := relativeCechSquareSourceMap hS hX.isAlgebraicStack
      (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f cellF
      A.base A.source A.chartMap A.chartComm
    let K := ringedToposCotangentComplex.{u + 1} (Ringed d)
    SheafOfModules.isFiniteLocallyFree (CechRing X hX A.source)
        ((DerivedCategory.homologyFunctor _ 0).obj K) →
      SheafOfModules.isFiniteLocallyFree (EtaleRing X)
        ((DerivedCategory.homologyFunctor _ 0).obj
          (RelativeDmCotangentPresentation.cotangentObject hX hS A)) := by
  intro cellF d K hK
  let ε := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) A.source hX
  let L := ringedToposTotalLeftPullback (SmallSheaf X) (CechSheaf X hX A.source) ε
  let F := Sheaf.modulePullback (SmallSheaf X) (CechSheaf X hX A.source) ε
  let M := RelativeDmCotangentPresentation.cotangentObject hX hS A
  have hdesc : ∀ N : SheafOfModules.{u + 1} (EtaleRing X),
      SheafOfModules.isFiniteLocallyFree (CechRing X hX A.source) (F.obj N) →
        SheafOfModules.isFiniteLocallyFree (EtaleRing X) N := by
    intro N
    exact finiteLocallyFree_of_sliceFunctors N (F.obj N)
      (cechAugmentation_sliceFunctors hX A.source N)
  apply hdesc
  obtain ⟨e⟩ : Nonempty (K ≅ L.obj M) := relativeDmCotangentDescentComparison A hX hS
  have hflat := relativeCotangentAugmentation_flat hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) A.source hX
  obtain ⟨hPush, _⟩ := Sheaf.moduleDirectImageAdjunction _ _ ε
  have hexact := (Sheaf.modulePullback_preserves_flat _ _ ε).2 hflat
  let _ : Limits.PreservesFiniteLimits F := hexact.1
  let _ : Limits.PreservesFiniteColimits F := hexact.2
  have hStructures := Sheaf.ringedToposTotalLeftPullback_structures _ _ ε
  obtain ⟨_, hHom⟩ := hStructures.2.2
  let Q := DerivedCategory.Q (C := SheafOfModules.{u + 1} (EtaleRing X))
  let c : Q.obj (Q.objPreimage M) ≅ M := Q.objObjPreimageIso M
  obtain ⟨α, _⟩ := hHom (Q.objPreimage M) 0
  let β := (DerivedCategory.homologyFunctor _ 0).mapIso (e ≪≫ L.mapIso c.symm)
  let ρ := (DerivedCategory.homologyFunctorFactors
    (SheafOfModules.{u + 1} (EtaleRing X)) 0).app (Q.objPreimage M)
  let γ := F.mapIso (ρ.symm ≪≫ (DerivedCategory.homologyFunctor _ 0).mapIso c)
  exact (SheafOfModules.isFiniteLocallyFree (CechRing X hX A.source)).prop_of_iso
    (β ≪≫ α ≪≫ γ) hK

end HodgeAtoms.Stack
