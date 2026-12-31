module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.singular_to_sheaf
import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Sheaf.Cochain
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.CochainOpenSections
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.SubdivisionCochain
import Other.AlgebraicGeometry.Cohomology.GlobalSections
public import Other.AlgebraicTopology.Sheaf.MapOfLocalStalks
public import TauCeti.AlgebraicTopology.Singular.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic
import TauCeti.Algebra.Homology.LinearYoneda
import TauCeti.Algebra.Homology.ModuleCat.Basic
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.CochainResolution
import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.OpenInjectiveResolution
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.cech_de_rham.sheaf_image_kappa

public section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped Manifold ContDiff

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- Step 2 (comparison map identification) of assessment 643 for
`cech_de_rham_total`: the total-complex equality of
`cechDeRham_total_sheafTotal` identifies the sheaf images of `[c]` and `[z]`.
The proof inverts the restriction augmentation on homology
(`cechToSheafCohomologyComparison_total_homology_iso` and
`restrictionAugmentationQuasiIsomorphism`), reads
`SheafSingular.singularToConstantSheafCohomology` through
`SheafSingular.singularToConstantSheafCohomology_hom` (ULift precomposition,
cocycle morphism, inverse augmentation), cancels the augmentation against
`t` by `a ≫ t = R.ι` (`CategoryTheory.InjectiveResolution.extEquivCohomologyClass_symm_mk_hom`),
and matches the injective-resolution identification `κ` in the definition of
`cechToSheafCohomologyComparison` by
`CochainComplex.HomComplex.homologyAddEquiv_precompMap`,
`CochainComplex.HomComplex.homologyAddEquiv_postcompMap` and
`TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections_naturality` at `1`. -/
@[blueprint "cech_de_rham_sheaf_identification"]
theorem cechDeRham_total_sheafIdentification {n : ℕ} (Y : Type) [TopologicalSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    {κ : Type} (U : κ → Opens Y) (hU : IsOpenCover U)
    (z : ((cechComplexFunctor U).obj
      (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj).cycles 2)
    (c : (AlgebraicTopology.Singular.SingularCochainComplex ℤ
      (TopCat.of Y)).cycles 2)
    (htot : ∀ (R : CategoryTheory.InjectiveResolution
        (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)))
      (t : AlgebraicTopology.Singular.singularCochainSheafComplex ℤ (TopCat.of Y) ⟶
        R.cocomplex),
      AlgebraicTopology.Singular.constantsToSingularCochainSheafComplex ℤ
          (TopCat.of Y) ≫ t = R.ι →
      HomologicalComplex.homologyMap
          (restrictionAugmentation (TopCat.of Y) κ U R.cocomplex) 2
          (HomologicalComplex.homologyMap
            ((((CategoryTheory.evaluation (Opens (TopCat.of Y))ᵒᵖ AddCommGrpCat.{0}).obj
                (op ⊤)).mapHomologicalComplex (ComplexShape.up ℕ)).map
              (((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{0}).mapHomologicalComplex (ComplexShape.up ℕ)).map t)) 2
            (HomologicalComplex.homologyMap
              (AlgebraicTopology.Singular.topOpenToGlobalSingularCochainSheafComplex ℤ
                (TopCat.of Y)) 2
              (AlgebraicTopology.Singular.ordinarySingularCohomologyEquivGlobalRaw ℤ
                (TopCat.of Y) 2
                ((AlgebraicTopology.Singular.SingularCochainComplex ℤ
                  (TopCat.of Y)).homologyπ 2 c))))
        = (cechToSheafCohomologyComparison_total_homology_iso (TopCat.of Y) κ U R 2).hom
            (HomologicalComplex.homologyMap
              (cechResolutionAugmentation κ U
                (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)) R) (2 : ℤ)
              ((((cechComplexFunctor U).obj
                  (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj).extendHomologyIso
                  ComplexShape.embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl).inv
                (((cechComplexFunctor U).obj
                  (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj).homologyπ
                    2 z)))) :
    SheafSingular.singularToConstantSheafCohomology n Y 2
        ((AlgebraicTopology.Singular.SingularCochainComplex ℤ
          (TopCat.of Y)).homologyπ 2 c)
      = cechToSheafCohomologyComparison (TopCat.of Y) κ U hU
          (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)) 2
          (((cechComplexFunctor U).obj
            (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj).homologyπ 2 z) := by
  classical
  have hXbasis := cechDeRham_total_sheafKappa_contractibleBasis (n := n) Y
  haveI hmono : Mono (AlgebraicTopology.Singular.constantsToSingularCochainSheafComplex ℤ
      (TopCat.of Y)) :=
    AlgebraicTopology.Singular.constantsToSingularCochainSheafComplex_mono ℤ (TopCat.of Y)
  haveI hqi : QuasiIso (AlgebraicTopology.Singular.constantsToSingularCochainSheafComplex ℤ
      (TopCat.of Y)) :=
    AlgebraicTopology.Singular.constantsToSingularCochainSheafComplex_quasiIso_of_contractibleOpenBasis ℤ hXbasis
  set R : CategoryTheory.InjectiveResolution
      (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)) :=
    CategoryTheory.injectiveResolution
      (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)) with hRdef
  set t : AlgebraicTopology.Singular.singularCochainSheafComplex ℤ (TopCat.of Y) ⟶
      R.cocomplex :=
    CochainComplex.liftToInjectiveNat
      (AlgebraicTopology.Singular.constantsToSingularCochainSheafComplex ℤ (TopCat.of Y)) R.ι
      (fun m => R.injective m) with htdef
  have ht : AlgebraicTopology.Singular.constantsToSingularCochainSheafComplex ℤ
      (TopCat.of Y) ≫ t = R.ι :=
    CochainComplex.comp_liftToInjectiveNat _ _ _
  have htot0 := htot R t ht
  set compκ := Classical.choose (mathlib_sheaf_h_derived_sections
    (Opens.grothendieckTopology (TopCat.of Y)) CategoryTheory.Limits.isTerminalTop) with hκdef
  haveI hIsoR : IsIso (HomologicalComplex.homologyMap
      (restrictionAugmentation (TopCat.of Y) κ U R.cocomplex) 2) :=
    restrictionAugmentationQuasiIsomorphism (TopCat.of Y) κ U hU
      (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)) R 2
  set w :=
    HomologicalComplex.homologyMap
      ((((CategoryTheory.evaluation (Opens (TopCat.of Y))ᵒᵖ AddCommGrpCat.{0}).obj
            (op ⊤)).mapHomologicalComplex (ComplexShape.up ℕ)).map
          (((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y))
            AddCommGrpCat.{0}).mapHomologicalComplex (ComplexShape.up ℕ)).map t)) 2
      (HomologicalComplex.homologyMap
        (AlgebraicTopology.Singular.topOpenToGlobalSingularCochainSheafComplex ℤ
          (TopCat.of Y)) 2
        (AlgebraicTopology.Singular.ordinarySingularCohomologyEquivGlobalRaw ℤ
          (TopCat.of Y) 2
          ((AlgebraicTopology.Singular.SingularCochainComplex ℤ
            (TopCat.of Y)).homologyπ 2 c))) with hwdef
  have hA : compκ (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)) R 2
      (cechToSheafCohomologyComparison (TopCat.of Y) κ U hU
        (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)) 2
        (((cechComplexFunctor U).obj
          (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj).homologyπ 2 z))
    = (cechToSheafCohomologyComparison_globalSections_homology_iso (TopCat.of Y) R 2).hom w := by
    have e := (compκ (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)) R 2).apply_symm_apply
      ((((((cechComplexFunctor U).obj
            (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj).extendHomologyIso
            ComplexShape.embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl).inv ≫
          HomologicalComplex.homologyMap (cechResolutionAugmentation κ U
            (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)) R) (2 : ℤ) ≫
          (cechToSheafCohomologyComparison_total_homology_iso (TopCat.of Y) κ U R 2).hom) ≫
        (asIso (HomologicalComplex.homologyMap
          (restrictionAugmentation (TopCat.of Y) κ U R.cocomplex) 2)).inv ≫
        (cechToSheafCohomologyComparison_globalSections_homology_iso
          (TopCat.of Y) R 2).hom).hom
        (((cechComplexFunctor U).obj
          (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj).homologyπ 2 z))
    refine e.trans ?_
    apply Eq.trans (congrArg (fun y =>
      (cechToSheafCohomologyComparison_globalSections_homology_iso (TopCat.of Y) R 2).hom
        ((asIso (HomologicalComplex.homologyMap
          (restrictionAugmentation (TopCat.of Y) κ U R.cocomplex) 2)).inv.hom y)) htot0.symm)
    exact congrArg
      (cechToSheafCohomologyComparison_globalSections_homology_iso (TopCat.of Y) R 2).hom
      (CategoryTheory.Iso.hom_inv_id_apply
        (asIso (HomologicalComplex.homologyMap
          (restrictionAugmentation (TopCat.of Y) κ U R.cocomplex) 2)) w)
  have hB : compκ (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)) R 2
      (SheafSingular.singularToConstantSheafCohomology n Y 2
        ((AlgebraicTopology.Singular.SingularCochainComplex ℤ (TopCat.of Y)).homologyπ 2 c))
      = (cechToSheafCohomologyComparison_globalSections_homology_iso (TopCat.of Y) R 2).hom w :=
    cechDeRham_total_sheafKappa Y R t ht c
  apply (compκ (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)) R 2).injective
  rw [hA]
  exact hB

end HodgeAtoms
