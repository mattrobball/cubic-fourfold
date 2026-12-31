module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square.lift_identification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation
public import HodgeAtoms.Nodes.Concepts.cech_derived_pullback_to_dm
public import HodgeAtoms.Nodes.Concepts.lisse_etale_relative_cotangent_public.representedSmoothCech
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.degreeRestriction_module_isIso
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_locally_small
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models.dmPresentationAugmentationChartCompat

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj _ ⟶ TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj _)

/-- Pasting the level augmentation 2-cell between the composition
comparisons: the composite of the inverse composition comparison for
`f, augX`, the comparison of the 2-cell `geom`, and the composition
comparison for `augS, dn` is an invertible 2-morphism `δn` between the
composed level ringed-topos morphisms, with the displayed inverse-image
formula. -/
private theorem dmPresentationAugmentation_levelIso
    {X S Un Vn : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hUn : IsDeligneMumford Un) (hVn : IsDeligneMumford Vn)
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (augX : Un.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (augS : Vn.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (dn : Un.toSchPseudofunctor ⟶ Vn.toSchPseudofunctor)
    (geom : dn ≫ augS ≅ augX ≫ f) :
    ∃ δn : Sheaf.RingedToposMorphism.Iso
        ((inducedEtaleRingedToposMorphism f hS hX).comp
          (inducedEtaleRingedToposMorphism augX hX hUn))
        ((inducedEtaleRingedToposMorphism augS hS hVn).comp
          (inducedEtaleRingedToposMorphism dn hVn hUn)),
      ∀ A : Sheaf (etaleTopology S.toSchPseudofunctor) (Type (u + 1)),
        δn.toGeometricIso.alpha.hom.app A =
          (etaleRingedToposCompositionIso f augX hS hX hUn).toGeometricIso.alpha.inv.app A ≫
          (etaleRingedToposTwoCellIso (f := augX ≫ f) (g := dn ≫ augS)
            hS hUn geom.symm).toGeometricIso.alpha.hom.app A ≫
          (etaleRingedToposCompositionIso augS dn hS hVn hUn).toGeometricIso.alpha.hom.app A := by
  refine ⟨(ringedToposIsoSymm
      (etaleRingedToposCompositionIso f augX hS hX hUn)).trans
    ((etaleRingedToposTwoCellIso (f := augX ≫ f) (g := dn ≫ augS)
        hS hUn geom.symm).trans
      (etaleRingedToposCompositionIso augS dn hS hVn hUn)), fun A => ?_⟩
  simp [ringedToposIsoSymm_alpha, Sheaf.RingedToposMorphism.Iso.trans_alpha,
    (Sheaf.RingedToposMorphism.geometricIsoFromInverseImage_projections
      (etaleRingedToposCompositionIso f augX hS hX hUn).toGeometricIso.alpha.symm).1]

set_option backward.isDefEq.respectTransparency false in
/-- Detection of the augmentation-square cotangent base-change isomorphism
from its levelwise instances: if at every Čech level `n` the small-étale
cotangent base-change map for the level augmentation square is invertible
(for every comparison coherent with the level 2-cell), then the total-site
map of `dm_presentation_augmentation_cotangent_base_change_iso` is
invertible. Degree inclusions jointly detect isomorphisms on the total
site, and on image charts the pullback and ring maps are the levelwise
ones, where the given comparison `δ` restricts through its
on-representables compatibility. -/
@[blueprint "dm_presentation_augmentation_of_levelwise"]
theorem dmPresentationAugmentation_of_levelwise
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (B : RelativeDmCotangentPresentation (X := X) (S := S) f)
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    (hlevel : ∀ (n : SemiSimplexCategoryᵒᵖ)
      [HasDerivedCategory.{u + 1}
        (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
          (ofAlgSpace ((representedSmoothCech X hX.isAlgebraicStack B.source).obj n)).toSchPseudofunctor)))]
      [HasDerivedCategory.{u + 1}
        (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
          (ofAlgSpace ((representedSmoothCech S hS.isAlgebraicStack B.base).obj n)).toSchPseudofunctor)))],
      let hUn := algebraicSpace_isDeligneMumford
        ((representedSmoothCech X hX.isAlgebraicStack B.source).obj n)
      let hVn := algebraicSpace_isDeligneMumford
        ((representedSmoothCech S hS.isAlgebraicStack B.base).obj n)
      let dmap := relativeCechSquareSourceMap hS.isAlgebraicStack hX.isAlgebraicStack
        (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
        (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f
        ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f) ≪≫
          (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
        B.base B.source B.chartMap B.chartComm
      let augX := relativeCechSourceAugmentation hX.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) B.source n
      let augS := relativeCechSourceAugmentation hS.isAlgebraicStack
        (𝟙 S.toSchPseudofunctor) (stackIdentity_isRepresentable S) B.base n
      let dn := HodgeAtoms.Stack.ofPresheafHom (dmap.app n).hom
      let rf := inducedEtaleRingedToposMorphism f hS hX
      let rdn := inducedEtaleRingedToposMorphism dn hVn hUn
      let raugX := inducedEtaleRingedToposMorphism augX hX hUn
      let raugS := inducedEtaleRingedToposMorphism augS hS hVn
      ∀ (δn : Sheaf.RingedToposMorphism.Iso (rf.comp raugX) (raugS.comp rdn)),
        IsIso (ringedToposCotangentBaseChange.{u + 1} rf rdn raugS raugX δn)) :
    let idT : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idT' : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
    let hIdT := stackIdentity_isRepresentable X
    let hIdT' := stackIdentity_isRepresentable S
    let g := inducedEtaleRingedToposMorphism f hS hX
    let cell : f ≫ idT' ≅ idT ≫ f :=
      Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f ≪≫
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
    let d := relativeCechSquareSourceMap hS.isAlgebraicStack hX.isAlgebraicStack
      idT' idT hIdT' hIdT f f cell B.base B.source B.chartMap B.chartComm
    let φ := SimplicialSpaceEtaleSite.ringedToposMorphism d
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d)
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack idT hIdT B.source hX
    let ε' := relativeCotangentAugmentation hS.isAlgebraicStack idT' hIdT' B.base hS
    let diagram := representedSmoothCech X hX.isAlgebraicStack B.source
    letI := cechSiteHasDerivedCategory diagram
    ∀ (qAux : _ ⟶ _)
        (points : relativeCechSquareHasPoints hS.isAlgebraicStack hX.isAlgebraicStack
          idT' idT hIdT' hIdT f f cell B.base B.source B.chartMap B.chartComm d qAux)
        (δ : Sheaf.RingedToposMorphism.Iso (ε'.comp φ) (g.comp ε))
        (δ' : Sheaf.RingedToposMorphism.Iso (g.comp ε) (ε'.comp φ)),
      δ'.toGeometricIso.alpha = δ.toGeometricIso.alpha.symm →
      relativeCechSquareAugmentationOnRepresentables hS hX
        hS.isAlgebraicStack hX.isAlgebraicStack idT' idT hIdT' hIdT f f cell
        B.base B.source B.chartMap B.chartComm points δ →
      IsIso (ringedToposCotangentBaseChange.{u + 1} g φ ε' ε δ') := by
  intro idT idT' hIdT hIdT' g cell d φ ε ε' diagram qAux points δ δ' hα hrep
  have happ : ∀ {E : Type (u + 1)} [Category.{u + 1} E] {J : GrothendieckTopology E}
      {R : Sheaf J RingCat.{u + 1}} [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} R)]
      {X Y : DerivedCategory (SheafOfModules.{u + 1} R)} (φ' : X ⟶ Y), IsIso φ' →
      ∀ (j : ℤ) (V : E), IsIso
        (((HomologicalComplexUpToQuasiIso.homologyFunctor (SheafOfModules.{u + 1} R)
            (ComplexShape.up ℤ) j).map φ').val.app (op V)) := by
    intro E _ J R _ X Y φ' hφ j V
    haveI := hφ
    have hi : IsIso ((HomologicalComplexUpToQuasiIso.homologyFunctor (SheafOfModules.{u + 1} R)
        (ComplexShape.up ℤ) j).map φ') := Functor.map_isIso _ φ'
    haveI : IsIso ((HomologicalComplexUpToQuasiIso.homologyFunctor (SheafOfModules.{u + 1} R)
        (ComplexShape.up ℤ) j).map φ').val :=
      (isIso_iff_of_reflects_iso _ (SheafOfModules.forget R)).mpr hi
    refine ⟨(CategoryTheory.inv
      ((HomologicalComplexUpToQuasiIso.homologyFunctor (SheafOfModules.{u + 1} R)
        (ComplexShape.up ℤ) j).map φ').val).app (op V), ?_, ?_⟩
    · rw [← PresheafOfModules.comp_app, CategoryTheory.IsIso.hom_inv_id]
      rfl
    · rw [← PresheafOfModules.comp_app, CategoryTheory.IsIso.inv_hom_id]
      rfl
  rw [DerivedCategory.isIso_iff]
  intro i
  apply SimplicialSpaceEtaleSite.isIso_of_forall_degreeInclusion_isIso_app
  intro n W
  letI := derivedSheafLocallySmall
    (ringCatSheaf (structureSheafCommRing (ofAlgSpace ((representedSmoothCech X hX.isAlgebraicStack B.source).obj n)).toSchPseudofunctor))
  letI : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf
        (structureSheafCommRing (ofAlgSpace ((representedSmoothCech X hX.isAlgebraicStack B.source).obj n)).toSchPseudofunctor))) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  letI := derivedSheafLocallySmall
    (ringCatSheaf (structureSheafCommRing (ofAlgSpace ((representedSmoothCech S hS.isAlgebraicStack B.base).obj n)).toSchPseudofunctor))
  letI : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf
        (structureSheafCommRing (ofAlgSpace ((representedSmoothCech S hS.isAlgebraicStack B.base).obj n)).toSchPseudofunctor))) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  let hUn := algebraicSpace_isDeligneMumford
    ((representedSmoothCech X hX.isAlgebraicStack B.source).obj n)
  let hVn := algebraicSpace_isDeligneMumford
    ((representedSmoothCech S hS.isAlgebraicStack B.base).obj n)
  let augX := relativeCechSourceAugmentation hX.isAlgebraicStack
    (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) B.source n
  let augS := relativeCechSourceAugmentation hS.isAlgebraicStack
    (𝟙 S.toSchPseudofunctor) (stackIdentity_isRepresentable S) B.base n
  let dmap := relativeCechSquareSourceMap hS.isAlgebraicStack hX.isAlgebraicStack
    (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f
    ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f) ≪≫
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
    B.base B.source B.chartMap B.chartComm
  let dn := HodgeAtoms.Stack.ofPresheafHom (dmap.app n).hom
  let geom : dn ≫ augS ≅ augX ≫ f :=
    relativeCechSquareSourceAugmentationCell hS.isAlgebraicStack hX.isAlgebraicStack
      (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X)
      f f cell B.base B.source B.chartMap B.chartComm n
  obtain ⟨δn, hδn⟩ := dmPresentationAugmentation_levelIso hX hS hUn hVn f augX augS dn geom
  have hiso := hlevel n δn
  haveI hdeg := happ _ hiso i W
  letI := cechSiteHasDerivedCategory (representedSmoothCech X hX.isAlgebraicStack B.source)
  obtain ⟨e₁, e₂, heq⟩ := dmPresentationAugmentationChartCompat hX hS f B n geom δn hδn
    qAux points δ δ' hα hrep i W
  show IsIso (((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).map
      (ringedToposCotangentBaseChange.{u + 1} g φ ε' ε δ')).val.app
    (op ((SimplicialSpaceEtaleSite.degreeInclusion
      (representedSmoothCech X hX.isAlgebraicStack B.source) n).obj W)))
  haveI htot : IsIso ((((HomologicalComplexUpToQuasiIso.homologyFunctor _
        (ComplexShape.up ℤ) i).map
      (ringedToposCotangentBaseChange.{u + 1} g φ ε' ε δ')).val.app
    (op ((SimplicialSpaceEtaleSite.degreeInclusion
      (representedSmoothCech X hX.isAlgebraicStack B.source) n).obj W))) ≫ e₂.hom) := by
    rw [← heq]
    infer_instance
  have hfin : IsIso ((((HomologicalComplexUpToQuasiIso.homologyFunctor _
        (ComplexShape.up ℤ) i).map
      (ringedToposCotangentBaseChange.{u + 1} g φ ε' ε δ')).val.app
    (op ((SimplicialSpaceEtaleSite.degreeInclusion
      (representedSmoothCech X hX.isAlgebraicStack B.source) n).obj W))) ≫ e₂.hom ≫
      e₂.inv) := by
    rw [← Category.assoc]
    infer_instance
  simpa using hfin

end HodgeAtoms.Stack
