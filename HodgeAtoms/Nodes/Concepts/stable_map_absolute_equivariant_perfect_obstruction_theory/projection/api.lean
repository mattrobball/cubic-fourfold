module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cech_cotangent_cochain_split
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import all HodgeAtoms.Nodes.Concepts.cech_cotangent_cochain_split
import HodgeAtoms.Nodes.Concepts.cotangent_cochain_with_split_correction.api
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm.split_correction_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.inverse_image_preserves_flat

import all HodgeAtoms.Nodes.Concepts.cotangent_cochain_with_split_correction
import HodgeAtoms.Nodes.Concepts.split_pair_relative_derivation
public noncomputable section
open CategoryTheory.Pretriangulated CategoryTheory.Limits
open PresheafOfModulesOfCommRing

open CategoryTheory Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

theorem projection_isIso_of_single
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (F : DerivedCategory C ⥤ DerivedCategory D) [F.CommShift ℤ] [F.IsTriangulated]
    {K : CochainComplex C ℤ} {M N : C}
    (f : K ⟶ (CochainComplex.singleFunctor _ 0).obj M) (e : M ≅ N)
    (hz : IsZero (F.obj ((DerivedCategory.singleFunctor _ 0).obj N))) :
    IsIso (F.map (DerivedCategory.Q.map (CochainComplex.mappingCocone.fst f))) := by
  have ht := F.map_distinguished _ (DerivedCategory.mappingCocone_triangle_distinguished f)
  apply (Triangle.isZero₃_iff_isIso₁ _ ht).mp
  exact hz.of_iso (F.mapIso (((DerivedCategory.singleFunctorIsoCompQ _ 0).app M).symm ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso e))

theorem cechCorrectionProjection_isIso
    {W U V : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (t : U ⟶ V) (p₁ p₂ : W ⟶ U) (d : U ⟶ W)
    (hd₁ : d ≫ p₁ = 𝟙 U) (hd₂ : d ≫ p₂ = 𝟙 U) (ht : p₁ ≫ t = p₂ ≫ t)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U)))]
    {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D]
    (F : DerivedCategory (SheafOfModules.{u+1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U))) ⥤ DerivedCategory D)
    [F.CommShift ℤ] [F.IsTriangulated]
    (hz : IsZero (F.obj ((DerivedCategory.singleFunctor _ 0).obj
      ((Sheaf.modulePullback _ _ (Ringed d)).obj (sheafDifferentialPair
        (Ringed p₁).structureMap).1)))) :
    IsIso (F.map (DerivedCategory.Q.map
      (cechCotangentCochainSplit.toCotangent t p₁ p₂ d hd₁ hd₂ ht))) := by
  let P := cechRingedSplitPair t p₁ p₂ d hd₁ hd₂ ht
  obtain ⟨e⟩ := splitCorrectionModule_iso_modulePullback (Ringed p₁) (Ringed d) P.choose
  unfold cechCotangentCochainSplit.toCotangent cotangentCochainWithSplitCorrection.toCotangent
  dsimp only
  exact projection_isIso_of_single F _ e hz

end HodgeAtoms.Stack
