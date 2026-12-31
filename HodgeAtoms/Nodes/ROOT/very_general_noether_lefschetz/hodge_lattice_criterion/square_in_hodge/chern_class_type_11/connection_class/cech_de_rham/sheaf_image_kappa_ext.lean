module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.cech_de_rham.sheaf_image_ext_identity
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.singular_to_sheaf
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_sigma_hom_description
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.cech_de_rham.sheaf_image_kappa_alpha
public import StacksFrontier.Homology.HomComplex.RHom
public import Other.AlgebraicGeometry.Cohomology.GlobalSections

public section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Ext half of `cechDeRham_total_sheafKappa`: after `singularToConstantSheafCohomology_hom`,
`extIdentity` identifies the Ext class with the HomComplex class of the composite cocycle. -/
theorem cechDeRham_total_sheafKappa_extStep {n : ℕ} (Y : Type)
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    (R : CategoryTheory.InjectiveResolution
      (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)))
    (t : AlgebraicTopology.Singular.singularCochainSheafComplex ℤ (TopCat.of Y) ⟶
      R.cocomplex)
    (ht : AlgebraicTopology.Singular.constantsToSingularCochainSheafComplex ℤ
        (TopCat.of Y) ≫ t = R.ι)
    (c : (AlgebraicTopology.Singular.SingularCochainComplex ℤ (TopCat.of Y)).cycles 2)
    (hXbasis : ∀ (x : TopCat.of Y) (V : Opens (TopCat.of Y)), x ∈ V →
      ∃ W : Opens (TopCat.of Y), x ∈ W ∧ ContractibleSpace W ∧ W ≤ V) :
    let X : TopCat.{0} := TopCat.of Y
    let S := (AlgebraicTopology.Singular.singularCochainSheafComplex ℤ X).extend
      ComplexShape.embeddingUpNat
    let A := (CochainComplex.singleFunctor (TopCat.Sheaf AddCommGrpCat.{0} X) 0).obj
      (TopCat.Sheaf.const X (AddCommGrpCat.of ℤ))
    let FW := TopCat.Sheaf.forget AddCommGrpCat X
    let EW := (evaluation (Opens X)ᵒᵖ AddCommGrpCat).obj (.op ⊤)
    let GW := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
    letI : FW.Additive := (fun (U : TopCat.{0}) => (inferInstance :
      (TopCat.Sheaf.forget AddCommGrpCat.{0} U).Additive)) X
    letI : EW.Additive := by dsimp [EW]; infer_instance
    letI : GW.Additive := (fun (U : TopCat.{0}) => (inferInstance :
      (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor U).Additive)) X
    let eComp : FW ⋙ EW ≅ GW := Iso.refl _
    let eΓ : TopCat.Sheaf.globalSectionsComplexInt X S ≅
        (AlgebraicTopology.Singular.globalSingularCochainSheafComplex ℤ X).extend
          ComplexShape.embeddingUpNat :=
      HomologicalComplex.mapExtendCanonicalIso GW
        (AlgebraicTopology.Singular.singularCochainSheafComplex ℤ X)
        ComplexShape.embeddingUpNat ≪≫
        (ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat).mapIso
          ((Functor.mapHomologicalComplexCompIso eComp (ComplexShape.up ℕ)).app
            (AlgebraicTopology.Singular.singularCochainSheafComplex ℤ X)).symm
    let cls := CochainComplex.HomComplex.homologyAddEquiv A S (2 : ℤ)
          ((HomologicalComplex.homologyMapIso
              (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections X S)
              (2 : ℤ)).symm.addCommGroupIsoToAddEquiv
            ((HomologicalComplex.homologyMapIso eΓ (2 : ℤ)).symm.addCommGroupIsoToAddEquiv
              (((AlgebraicTopology.Singular.globalSingularCochainSheafComplex ℤ X).extendHomologyIso
                  ComplexShape.embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl).symm.addCommGroupIsoToAddEquiv
                ((HomologicalComplex.homologyMap
                    (AlgebraicTopology.Singular.topOpenToGlobalSingularCochainSheafComplex ℤ X) 2).hom
                  (AlgebraicTopology.Singular.ordinarySingularCohomologyEquivGlobalRaw ℤ X 2
                    ((AlgebraicTopology.Singular.SingularCochainComplex ℤ X).homologyπ 2 c))))))
    ∃ z : CochainComplex.HomComplex.Cocycle A S (2 : ℤ),
      CochainComplex.HomComplex.CohomologyClass.mk z = cls ∧
      R.extEquivCohomologyClass
        (SheafSingular.singularToConstantSheafCohomology n Y 2
          ((AlgebraicTopology.Singular.SingularCochainComplex ℤ X).homologyπ 2 c)) =
        Stacks.cohomologyClassPrecomp ((CochainComplex.singleFunctor _ 0).map
          ((TopCat.Sheaf.constantFunctor X).map (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom))
          R.cochainComplex ((2 : ℕ) : ℤ)
          (Stacks.cohomologyClassPostcomp A (HomologicalComplex.extendMap t ComplexShape.embeddingUpNat)
            ((2 : ℕ) : ℤ) (CochainComplex.HomComplex.CohomologyClass.mk z)) := by
  intro X S A FW EW GW eComp eΓ cls
  obtain ⟨z, hz⟩ := cls.mk_surjective
  refine ⟨z, hz, ?_⟩
  let ε :=
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
        (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)) 0 0 rfl).inv ≫
        HomologicalComplex.extendMap
          (AlgebraicTopology.Singular.constantsToSingularCochainSheafComplex ℤ
            (TopCat.of Y)) ComplexShape.embeddingUpNat
  let ιsm : TopCat.Sheaf.const X (AddCommGrpCat.of (ULift ℤ)) ⟶
      TopCat.Sheaf.const X (AddCommGrpCat.of ℤ) :=
      (TopCat.Sheaf.constantFunctor (TopCat.of Y)).map
        (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom
  let C := TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of Y)
  letI : HasDerivedCategory C := HasDerivedCategory.standard _
  letI : ∀ K L : CochainComplex C ℤ,
      Localization.HasSmallLocalizedShiftedHom.{1}
        (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) ℤ K L := fun _ _ _ _ ↦
    Localization.hasSmallLocalizedHom_of_isLocalization _ DerivedCategory.Q
  haveI hqi : QuasiIso (AlgebraicTopology.Singular.constantsToSingularCochainSheafComplex ℤ
      (TopCat.of Y)) :=
    AlgebraicTopology.Singular.constantsToSingularCochainSheafComplex_quasiIso_of_contractibleOpenBasis ℤ hXbasis
  haveI : QuasiIso ε := by
    have h1 : QuasiIso (HomologicalComplex.extendMap
        (AlgebraicTopology.Singular.constantsToSingularCochainSheafComplex ℤ
          (TopCat.of Y)) ComplexShape.embeddingUpNat) :=
      (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr hqi
    dsimp [ε]
    infer_instance
  haveI : IsIso (DerivedCategory.Q.map ε) := by infer_instance
  set t' := HomologicalComplex.extendMap t ComplexShape.embeddingUpNat
  have hεt : ε ≫ t' = R.ι' := by
    dsimp [ε, t']
    rw [Category.assoc, ← HomologicalComplex.extendMap_comp, ht]
    rfl
  have hσ := SheafSingular.singularToConstantSheafCohomology_hom n Y 2
    ((AlgebraicTopology.Singular.SingularCochainComplex ℤ X).homologyπ 2 c) z hz
  have hext := extIdentity (C := C) R ε t' hεt ιsm z
    (SheafSingular.singularToConstantSheafCohomology n Y 2
      ((AlgebraicTopology.Singular.SingularCochainComplex ℤ X).homologyπ 2 c)) hσ
  exact hext.trans (cechDeRham_total_sheafKappa_xt_eq_prePost
    ((CochainComplex.singleFunctor C 0).map ιsm) t' z)

end HodgeAtoms
