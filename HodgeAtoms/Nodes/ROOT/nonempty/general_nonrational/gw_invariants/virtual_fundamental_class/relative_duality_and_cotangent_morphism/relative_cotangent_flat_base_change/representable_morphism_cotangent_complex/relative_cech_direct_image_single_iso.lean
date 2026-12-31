module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_quasicoherent_of_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_quasicoherent_unit_iso_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_pullback_single_comparison_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u w

section general

variable {C₀ D₀ : Type w} [SmallCategory.{w} C₀] [SmallCategory.{w} D₀]
  {J₀ : GrothendieckTopology C₀} {K₀ : GrothendieckTopology D₀}
  {R₀ : Sheaf J₀ CommRingCat.{w}} {S₀ : Sheaf K₀ CommRingCat.{w}}

/-- If the unit of the derived adjunction is invertible at a module `N` placed in degree zero and
the module pullback is exact, then the derived direct image of the pullback of `N` is `N`. -/
private theorem nonempty_directImage_single_iso (φ : RingedToposMorphism R₀ S₀)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₀))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S₀))]
    [(moduleDirectImage φ).Additive]
    (hlim : PreservesFiniteLimits (modulePullback R₀ S₀ φ))
    (hcolim : PreservesFiniteColimits (modulePullback R₀ S₀ φ))
    (N : SheafOfModules.{w} (ringCatSheaf R₀)) (F : SheafOfModules.{w} (ringCatSheaf S₀))
    (e : (modulePullback R₀ S₀ φ).obj N ≅ F)
    (A : ringedToposTotalLeftPullback R₀ S₀ φ ⊣ unboundedTotalDirectImage φ)
    (hA : IsIso (A.unit.app ((DerivedCategory.singleFunctor _ 0).obj N))) :
    Nonempty ((unboundedTotalDirectImage φ).obj ((DerivedCategory.singleFunctor _ 0).obj F) ≅
      (DerivedCategory.singleFunctor _ 0).obj N) := by
  have hAdd : (modulePullback R₀ S₀ φ).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R₀ S₀ φ).choose
  have hcmp := relativeCechPullbackSingleComparisonIso R₀ S₀ φ hlim hcolim
    ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N)
  let e₁ : (ringedToposTotalLeftPullback R₀ S₀ φ).obj
      ((DerivedCategory.singleFunctor _ 0).obj N) ≅
      DerivedCategory.Q.obj (((modulePullback R₀ S₀ φ).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N)) :=
    @asIso _ _ _ _ ((ringedToposPullbackCochainComparison R₀ S₀ φ).app
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N)) hcmp
  let e₂ : DerivedCategory.Q.obj (((modulePullback R₀ S₀ φ).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj N)) ≅
      (DerivedCategory.singleFunctor _ 0).obj ((modulePullback R₀ S₀ φ).obj N) :=
    DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex
      (modulePullback R₀ S₀ φ) (ComplexShape.up ℤ) 0).app N)
  exact ⟨(unboundedTotalDirectImage φ).mapIso
      (e₁ ≪≫ e₂ ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso e).symm ≪≫
    (@asIso _ _ _ _ _ hA).symm⟩

end general

local notation "SmallRing" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
set_option quotPrecheck false in
local notation "TotalRing" X:arg hS:arg f:arg hf:arg a:arg =>
  SimplicialSpaceEtaleSite.structureSheaf
    (strictifyRepresentedDiagram
      (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
      (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2))

/-- The direct image along the smooth relative Čech augmentation of a quasi-coherent module is
quasi-coherent, and it computes the derived direct image of that module placed in degree zero. -/
@[blueprint "relative_cech_direct_image_single_iso"]
theorem relativeCechDirectImageSingleIso
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S) (f : StackInGroupoids.Hom X S)
    (hf : IsRepresentableWith (fun _ _ _ => True) f) (a : SmoothAtlas S.toSchPseudofunctor)
    (hX : IsDeligneMumford X)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))]
    (F : SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))
    (hF : SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a)) F) :
    let ε := relativeCotangentAugmentation hS f hf a hX
    letI := _root_.Child1 ε
    SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X)) ((moduleDirectImage ε).obj F) ∧
      Nonempty ((unboundedTotalDirectImage ε).obj ((DerivedCategory.singleFunctor _ 0).obj F) ≅
        (DerivedCategory.singleFunctor _ 0).obj ((moduleDirectImage ε).obj F)) := by
  intro ε
  let _ := _root_.Child1 ε
  have hc : IsIso ((modulePullbackDirectImageAdjunction (SmallRing X) (TotalRing X hS f hf a)
      ε).counit.app F) := relativeCechDescentModuleCounitIso hS f hf a hX F hF
  let e : (modulePullback (SmallRing X) (TotalRing X hS f hf a) ε).obj
      ((moduleDirectImage ε).obj F) ≅ F := @asIso _ _ _ _ _ hc
  have hP : SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a))
      ((modulePullback (SmallRing X) (TotalRing X hS f hf a) ε).obj
        ((moduleDirectImage ε).obj F)) :=
    (SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a))).prop_of_iso e.symm hF
  have hN : SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X))
      ((moduleDirectImage ε).obj F) :=
    relativeCechIsQuasicoherentOfPullback hS f hf a hX _ hP
  let T := strictifyRepresentedDiagram
    (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
    (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2)
  let K := SimplicialSpaceEtaleSite.topology T
  let α := (sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).map ε.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1} K).inv.app
      (ringCatSheaf (TotalRing X hS f hf a))
  let _ : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _) α.hom)
  let _ : (SheafOfModules.pushforward (F := 𝟭 _) (J := K) (K := K) α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction (F := 𝟭 _) (J := K) (K := K) α).isRightAdjoint
  have hexact := (modulePullback_preserves_flat (SmallRing X) (TotalRing X hS f hf a) ε).2
    (relativeCotangentAugmentation_flat hS f hf a hX)
  exact ⟨hN, nonempty_directImage_single_iso ε hexact.1 hexact.2 _ F e
    (derivedPullbackDirectImageAdjunction (SmallRing X) (TotalRing X hS f hf a) ε).derivedAdj
    (relativeCechQuasicoherentSingleUnitIso hS f hf a hX _ hN _ 0)⟩

end HodgeAtoms.Stack
