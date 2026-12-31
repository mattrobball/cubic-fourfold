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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.cech_augmentation_slice_functors

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_total_homology_finite_locally_free
import StacksFrontier.CategoryTheory.Sites.Cohomology.TorAmplitude.IntervalDescent
import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentGrothendieck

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

set_option backward.isDefEq.respectTransparency false in
/-- Concentration in degree zero descends from the smooth chart along the flat augmentation. -/
theorem smoothChartCotangentHomologyVanishes
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (A : RelativeDmCotangentPresentation f) (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X))]
    (hc : Smooth A.chartMap) (j : ℤ) (hj : j ≠ 0) :
    Limits.IsZero ((DerivedCategory.homologyFunctor _ j).obj
      (RelativeDmCotangentPresentation.cotangentObject hX hS A)) := by
  let R := CechRing X hX A.source
  letI := derivedSheafLocallySmall R
  letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} R) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  let ε := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) A.source hX
  let L := ringedToposTotalLeftPullback (SmallSheaf X) (CechSheaf X hX A.source) ε
  let F := Sheaf.modulePullback (SmallSheaf X) (CechSheaf X hX A.source) ε
  let M := RelativeDmCotangentPresentation.cotangentObject hX hS A
  let N := (DerivedCategory.homologyFunctor _ j).obj M
  suffices h : Limits.IsZero (F.obj N) by
    have hcover {C : Type (u + 1)} [SmallCategory C] (J : GrothendieckTopology C) :
        J.CoversTop id := by
      intro W
      refine GrothendieckTopology.covering_of_eq_top _ ?_
      ext Z g
      simp only [Sieve.top_apply, iff_true]
      exact ⟨W, ⟨g⟩⟩
    obtain ⟨I, U, hU, k, T, hT, _, ⟨e⟩⟩ :=
      cechAugmentation_sliceFunctors hX A.source N _ id (hcover _)
    refine Stacks.SheafOfModules.isZero_of_coversTop hU N fun i => ?_
    have hcol := hT i
    have hsmall : Limits.PreservesColimitsOfSize.{0,0} (T i) := Limits.preservesColimitsOfSize_shrink _
    have ho := Stacks.SheafOfModules.isZero_over h (k i)
    exact Limits.IsZero.of_iso
      (Limits.IsInitial.isInitialObj (T i) _ ho.isInitial).isZero (e i).symm
  obtain ⟨e⟩ : Nonempty (_ ≅ L.obj M) := relativeDmCotangentDescentComparison A hX hS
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
  obtain ⟨α, _⟩ := hHom (Q.objPreimage M) j
  let β := (DerivedCategory.homologyFunctor _ j).mapIso (e ≪≫ L.mapIso c.symm)
  let ρ := (DerivedCategory.homologyFunctorFactors
    (SheafOfModules.{u + 1} (EtaleRing X)) j).app (Q.objPreimage M)
  let γ := F.mapIso (ρ.symm ≪≫ (DerivedCategory.homologyFunctor _ j).mapIso c)
  exact Limits.IsZero.of_iso (smoothChartTotalHomologyVanishes A hX hS hc j hj)
    (β ≪≫ α ≪≫ γ).symm

end HodgeAtoms.Stack
