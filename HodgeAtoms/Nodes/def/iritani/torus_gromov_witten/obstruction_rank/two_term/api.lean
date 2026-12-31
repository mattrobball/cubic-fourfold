module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cech_cotangent_cochain_split
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
import all HodgeAtoms.Nodes.Concepts.cech_cotangent_cochain_split
import all HodgeAtoms.Nodes.Concepts.cotangent_cochain_with_split_correction
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.cotangentCochainMapOfDerivation_mappingCocone_iso
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm.split_correction_iso

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.derivation_arrow

public section

open CategoryTheory
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

/-- When the degree-zero augmentation of the cotangent complex of `t` is a quasi-isomorphism, the
corrected cotangent complex of the split pair `(p₁, p₂, d)` over `t` is the two-term complex given
by a map from the relative differentials of `t` to the pullback along `d` of the relative
differentials of `p₁`. -/
theorem cechCotangentCochainSplit_exists_twoTerm_iso
    {W U V : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (t : U ⟶ V) (p₁ p₂ : W ⟶ U) (d : U ⟶ W)
    (hd₁ : d ≫ p₁ = 𝟙 U) (hd₂ : d ≫ p₂ = 𝟙 U) (ht : p₁ ≫ t = p₂ ≫ t)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U)))]
    (hAug : IsIso (DerivedCategory.Q.map
      (cotangentDegreeZeroAugmentation_existsUnique (Ringed t).structureMap).choose)) :
    ∃ (M : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U)))
      (m : (sheafDifferentialPair (Ringed t).structureMap).1 ⟶ M),
      Nonempty (M ≅ (Sheaf.modulePullback _ _ (Ringed d)).obj
        (sheafDifferentialPair (Ringed p₁).structureMap).1) ∧
      Nonempty (DerivedCategory.Q.obj (cechCotangentCochainSplit t p₁ p₂ d hd₁ hd₂ ht) ≅
        DerivedCategory.Q.obj (CochainComplex.mappingCocone
          ((CochainComplex.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf
            (SimplicialSpaceEtaleSite.structureSheaf U))) 0).map m))) := by
  unfold cechCotangentCochainSplit cotangentCochainWithSplitCorrection
  dsimp only
  exact ⟨_, _, splitCorrectionModule_iso_modulePullback (Ringed p₁) (Ringed d) _,
    cotangentCochainMapOfDerivation_mappingCocone_iso (Ringed t).structureMap _ hAug⟩

/-- Canonically truncating the corrected complex leaves the ordinary
differentials of the chart in degree zero and the relative differentials of
the first projection restricted along the diagonal in degree one. -/
theorem cechCotangentCochainSplit_truncated_terms
    {W U V : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (t : U ⟶ V) (p₁ p₂ : W ⟶ U) (d : U ⟶ W)
    (hd₁ : d ≫ p₁ = 𝟙 U) (hd₂ : d ≫ p₂ = 𝟙 U) (ht : p₁ ≫ t = p₂ ≫ t)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U)))] :
    let T := ((cechCotangentCochainSplit t p₁ p₂ d hd₁ hd₂ ht).truncLE 1).truncGE 0
    Nonempty (T.X 0 ≅ (sheafDifferentialPair (Ringed t).structureMap).1) ∧
    Nonempty (T.X 1 ≅ (Sheaf.modulePullback _ _ (Ringed d)).obj
      (sheafDifferentialPair (Ringed p₁).structureMap).1) := by
  intro T
  have h : ∀ {M : SheafOfModules.{u + 1} (ringCatSheaf
      (SimplicialSpaceEtaleSite.structureSheaf U))}
      (δ : PresheafOfModulesOfCommRing.Derivation' M.val (Ringed t).structureMap.hom),
      Nonempty (M ≅ (Sheaf.modulePullback _ _ (Ringed d)).obj
        (sheafDifferentialPair (Ringed p₁).structureMap).1) →
      let A := ((CochainComplex.mappingCocone
        (cotangentCochainMapOfDerivation (Ringed t).structureMap δ)).truncLE 1).truncGE 0
      Nonempty (A.X 0 ≅ (sheafDifferentialPair (Ringed t).structureMap).1) ∧
      Nonempty (A.X 1 ≅ (Sheaf.modulePullback _ _ (Ringed d)).obj
        (sheafDifferentialPair (Ringed p₁).structureMap).1) := by
    intro M δ hM
    obtain ⟨a, b, _⟩ := cotangentCochainMapOfDerivation_truncated_arrow (Ringed t).structureMap δ
    exact ⟨⟨a⟩, ⟨b ≪≫ hM.some⟩⟩
  unfold T cechCotangentCochainSplit cotangentCochainWithSplitCorrection
  dsimp only
  exact h _ (splitCorrectionModule_iso_modulePullback (Ringed p₁) (Ringed d) _)

end HodgeAtoms.Stack
