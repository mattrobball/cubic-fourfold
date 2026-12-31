module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison
import all HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison

public section

open CategoryTheory TopologicalSpace Limits HomologicalComplex

namespace HodgeAtoms

/-- Value of `cechToSheafCohomologyComparison` from a preimage under the restriction
augmentation: for the chosen injective resolution `R` of `F`, if the Čech-side image
`Hb x` of a Čech class `x` (extension identification, resolution augmentation, total
comparison) is the image under the restriction augmentation of a class `w` of the
natural-number-indexed global-sections complex of `R`, then the comparison sends `x` to
the inverse, under the chosen derived-sections identification, of the integer-indexed
image of `w`. -/
theorem cechToSheafCohomologyComparison_eq_of_restrictionAugmentation
    (X : TopCat.{0}) (A : Type) (U : A → TopologicalSpace.Opens X)
    (hU : TopologicalSpace.IsOpenCover U)
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) (n : ℕ)
    (x : (((CategoryTheory.cechComplexFunctor
        (C := TopologicalSpace.Opens X) (A := AddCommGrpCat.{0}) U).obj
        ((CategoryTheory.sheafToPresheaf
          (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj F)).homology n : Type))
    (w : ((((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (CategoryTheory.injectiveResolution F).cocomplex).homology n :
          Type))
    (h : ConcreteCategory.hom
        (((((CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
            (A := AddCommGrpCat.{0}) U).obj
          ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X)
            AddCommGrpCat.{0}).obj F)).extendHomologyIso
          ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).inv ≫
        HomologicalComplex.homologyMap
          (cechResolutionAugmentation A U F (CategoryTheory.injectiveResolution F)) (n : ℤ) ≫
          (cechToSheafCohomologyComparison_total_homology_iso X A U
            (CategoryTheory.injectiveResolution F) n).hom)) x =
      ConcreteCategory.hom
        (HomologicalComplex.homologyMap
          (restrictionAugmentation X A U (CategoryTheory.injectiveResolution F).cocomplex) n) w) :
    cechToSheafCohomologyComparison X A U hU F n x =
      (Classical.choose
        (mathlib_sheaf_h_derived_sections
          (Opens.grothendieckTopology X) CategoryTheory.Limits.isTerminalTop) F
          (CategoryTheory.injectiveResolution F) n).symm
        (ConcreteCategory.hom
          (cechToSheafCohomologyComparison_globalSections_homology_iso X
            (CategoryTheory.injectiveResolution F) n).hom w) := by
  have : CategoryTheory.IsIso
      (HomologicalComplex.homologyMap
        (restrictionAugmentation X A U (CategoryTheory.injectiveResolution F).cocomplex) n) :=
    restrictionAugmentationQuasiIsomorphism X A U hU F (CategoryTheory.injectiveResolution F) n
  have hw : ConcreteCategory.hom
      (asIso (HomologicalComplex.homologyMap
        (restrictionAugmentation X A U (CategoryTheory.injectiveResolution F).cocomplex) n)).inv
      (ConcreteCategory.hom
        (HomologicalComplex.homologyMap
          (restrictionAugmentation X A U (CategoryTheory.injectiveResolution F).cocomplex) n) w) =
      w := by
    exact (asIso (HomologicalComplex.homologyMap
        (restrictionAugmentation X A U (CategoryTheory.injectiveResolution F).cocomplex) n)).hom_inv_id_apply w
  unfold cechToSheafCohomologyComparison
  dsimp only
  erw [AddMonoidHom.comp_apply]
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  erw [h, hw]
  rfl

end HodgeAtoms
