module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.slice_restriction_inverts_quasi_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_ringed_upgrade
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_projection_ringed_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_finite_locally_free_cochain_comparison_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.module_pullback_is_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.scalar_extension_isFinitePresentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_isFinitePresentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.flat_k_resolution_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.covering_sieve_epimorphism
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.pullback_preservation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
import StacksFrontier.CategoryTheory.Sites.Localization.ToposComparison
import StacksFrontier.CategoryTheory.Sites.SliceTopos.RelocalizationSheafTopoi
import StacksFrontier.AlgebraicGeometry.Spaces.InverseImageLocalPresentations
import TauCeti.Algebra.Homology.DerivedCategory.Functoriality
import Mathlib.CategoryTheory.Comma.Over.Pullback
import StacksFrontier.CategoryTheory.Sites.SlicePost.MorphismOfSites
import StacksFrontier.CategoryTheory.Sites.LocallyConstant.SectionRelocalizationFunctor

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] HasDerivedCategory.standard

universe v

/-- Chart-slice square from a section: slice projections, a slice ringed morphism
lying over `φ`, and an invertible 2-morphism identifying the two composites. -/
private theorem chartSliceSquareIsoFromSection
    {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J (Type (u + 1))] [HasSheafify K (Type (u + 1))]
    (U : C) (V : D)
    [HasWeakSheafify (J.over U) AddCommGrpCat.{u + 1}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{u + 1}]
    [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [J.WEqualsLocallyBijective (Type (u + 1))] [K.WEqualsLocallyBijective (Type (u + 1))]
    [((Over.forget U).sheafPushforwardContinuous (Type (u + 1)) (J.over U) J).IsRightAdjoint]
    [((Over.forget V).sheafPushforwardContinuous (Type (u + 1)) (K.over V) K).IsRightAdjoint]
    (R : Sheaf J CommRingCat.{u + 1}) (S : Sheaf K CommRingCat.{u + 1})
    (φ : Sheaf.RingedToposMorphism R S)
    (pHat : (presheafToSheaf K (Type (u + 1))).obj (yoneda.obj V) ⟶
      φ.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj U))) :
    ∃ (rEt : Sheaf.RingedToposMorphism R (R.over U))
      (rFl : Sheaf.RingedToposMorphism S (S.over V))
      (ψ : Sheaf.RingedToposMorphism (R.over U) (S.over V))
      (square : Sheaf.RingedToposMorphism.Iso (rEt.comp ψ) (φ.comp rFl)),
      Nonempty (Sheaf.modulePullback R (R.over U) rEt ≅
        SheafOfModules.overFunctor (ringCatSheaf R) U) ∧
      Nonempty (Sheaf.modulePullback S (S.over V) rFl ≅
        SheafOfModules.overFunctor (ringCatSheaf S) V) := by
  obtain ⟨rEt, eEt, _tEt, hRingEt, _hSecEt, ⟨hModEt⟩⟩ := sliceProjectionRingedMorphism R U
  obtain ⟨rFl, eFl, _tFl, hRingFl, _hSecFl, ⟨hModFl⟩⟩ := sliceProjectionRingedMorphism S V
  let eA := (Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := U) J).asEquivalence
  let eB := (Stacks.CategoryTheory.OverShriek.sheafFunctorToOver (U := V) K).asEquivalence
  let Ls : Over ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj U)) ⥤
      Over ((presheafToSheaf K (Type (u + 1))).obj (yoneda.obj V)) :=
    Over.post φ.geometric.L ⋙ Over.pullback pHat
  let adjPull : Over.pullback pHat ⊣ (Over.pullback pHat).rightAdjoint :=
    Adjunction.ofIsLeftAdjoint _
  let Rs : Over ((presheafToSheaf K (Type (u + 1))).obj (yoneda.obj V)) ⥤
      Over ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj U)) :=
    (Over.pullback pHat).rightAdjoint ⋙
      (Over.post φ.geometric.R ⋙ Over.pullback (φ.geometric.adj.unit.app _))
  have hAdjOver : Ls ⊣ Rs :=
    (Over.postAdjunctionLeft φ.geometric.adj).comp adjPull
  have hFlP : PreservesFiniteLimits φ.geometric.L := φ.geometric.preservesFiniteLimits
  letI := hFlP
  haveI : PreservesFiniteLimits Ls :=
    comp_preservesFiniteLimits (Over.post φ.geometric.L) (Over.pullback pHat)
  let ψGeom : GeometricMorphism (J.over U) (K.over V) :=
    { L := eA.functor ⋙ Ls ⋙ eB.inverse
      R := eB.functor ⋙ Rs ⋙ eA.inverse
      adj := (eA.toAdjunction.comp hAdjOver).comp eB.symm.toAdjunction }
  haveI : PreservesFiniteLimits ψGeom.L := inferInstance
  let Uhat := (presheafToSheaf J (Type (u + 1))).obj (yoneda.obj U)
  let Vhat := (presheafToSheaf K (Type (u + 1))).obj (yoneda.obj V)
  -- Library form of the chart-slice square: star ≫ post ≫ pullback ≅ L ≫ star
  let sqOver : Over.star Uhat ⋙ Ls ≅ φ.geometric.L ⋙ Over.star Vhat :=
    Functor.isoWhiskerRight (Stacks.CategoryTheory.starCompOverPostIso φ.geometric.L Uhat) (Over.pullback pHat) ≪≫
      Functor.isoWhiskerLeft φ.geometric.L (Over.starPullbackIsoStar pHat)
  let alphaIso : rEt.geometric.L ⋙ ψGeom.L ≅ φ.geometric.L ⋙ rFl.geometric.L :=
    Functor.isoWhiskerRight eEt ψGeom.L ≪≫
    Functor.isoWhiskerRight (Stacks.CategoryTheory.OverShriek.starCompSheafFunctorToOverIso J U).symm
      (Ls ⋙ eB.inverse) ≪≫
    Functor.isoWhiskerRight sqOver eB.inverse ≪≫
    Functor.isoWhiskerLeft φ.geometric.L
      (Functor.isoWhiskerRight (Stacks.CategoryTheory.OverShriek.starCompSheafFunctorToOverIso K V) eB.inverse) ≪≫
    Functor.isoWhiskerLeft (φ.geometric.L ⋙ K.overPullback (Type (u + 1)) V)
      eB.unitIso.symm ≪≫
    Functor.rightUnitor (φ.geometric.L ⋙ K.overPullback (Type (u + 1)) V) ≪≫
    Functor.isoWhiskerLeft φ.geometric.L eFl.symm
  let alphaGeoIso : GeometricMorphism.Iso (GeometricMorphism.comp rEt.geometric ψGeom)
      (GeometricMorphism.comp φ.geometric rFl.geometric) :=
    Sheaf.RingedToposMorphism.geometricIsoFromInverseImage alphaIso
  obtain ⟨sliceStructureMap, hStruct⟩ :=
    chartSliceRingedUpgrade R S φ U V rEt rFl eEt eFl hRingEt hRingFl ψGeom alphaGeoIso
  let ψ : Sheaf.RingedToposMorphism (R.over U) (S.over V) :=
    ⟨ψGeom, sliceStructureMap⟩
  have hStructure' :
      (Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison alphaGeoIso).hom.app R ≫
          (Sheaf.RingedToposMorphism.comp φ rFl).structureMap =
        (Sheaf.RingedToposMorphism.comp rEt ψ).structureMap := by
    simpa [ψ, Sheaf.RingedToposMorphism.comp] using hStruct
  let square : Sheaf.RingedToposMorphism.Iso (rEt.comp ψ) (φ.comp rFl) :=
    ⟨alphaGeoIso, hStructure'⟩
  exact ⟨rEt, rFl, ψ, square, ⟨hModEt⟩, ⟨hModFl⟩⟩


/-- Derived restriction of scalars along the structure-sheaf comparison,
computed on complexes. -/
private theorem etaleDerivedFactorsIso (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X) :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let A := SheafOfModules.{u + 1} (ringCatSheaf R)
    Nonempty ((DerivedCategory.Q ⋙
        (@Functor.mapDerivedCategory _ _ _ _ _ _ _ (HasDerivedCategory.standard _)
          (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom) _ _ _)) ≅
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard A)))) := by
  classical
  let R := structureSheafCommRing X.toSchPseudofunctor
  let A := SheafOfModules.{u + 1} (ringCatSheaf R)
  haveI : PreservesFiniteLimits
      (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom) :=
    (sheafRestrictEquivalence (structureSheafComparison X)).2.1
  haveI : PreservesFiniteColimits
      (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom) :=
    (sheafRestrictEquivalence (structureSheafComparison X)).2.2
  exact ⟨Functor.mapDerivedCategoryFactors _⟩

/-- The étale derived-module equivalence is, on cochain complexes, termwise
restriction of scalars along the structure-sheaf comparison, followed by the
change between the two quasi-isomorphism localizations. -/
theorem etaleDerivedCompQIso (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X) :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let A := SheafOfModules.{u + 1} (ringCatSheaf R)
    letI := derivedSheafLocallySmall (ringCatSheaf R)
    letI : HasDerivedCategory.{u + 1} A :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard A))
    Nonempty ((DerivedCategory.Q ⋙ (etaleDerivedModuleEquivalence X hX).functor) ≅
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison X).hom).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)) := by
  classical
  let R := structureSheafCommRing X.toSchPseudofunctor
  let A := SheafOfModules.{u + 1} (ringCatSheaf R)
  letI := derivedSheafLocallySmall (ringCatSheaf R)
  letI hsmall : HasDerivedCategory.{u + 1} A :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard A))
  haveI : PreservesFiniteLimits
      (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom) :=
    (sheafRestrictEquivalence (structureSheafComparison X)).2.1
  haveI : PreservesFiniteColimits
      (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom) :=
    (sheafRestrictEquivalence (structureSheafComparison X)).2.2
  have hspec := (Classical.choose_spec (Classical.choose_spec
    (structureSheafDerivedModuleEquivalence X hX))).choose_spec.1
  have heXfun : (etaleDerivedModuleEquivalence X hX).functor =
      (@Functor.mapDerivedCategory _ _ _ _ _ _ _ (HasDerivedCategory.standard _) (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom) _ _ _) ⋙
        (Localization.uniq (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard A)) (@DerivedCategory.Q _ _ _ hsmall) (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))).functor := by
    unfold etaleDerivedModuleEquivalence
    exact congrArg (· ⋙ _) hspec
  obtain ⟨hfact⟩ := etaleDerivedFactorsIso X hX
  refine ⟨?_⟩
  calc DerivedCategory.Q ⋙ (etaleDerivedModuleEquivalence X hX).functor
      = DerivedCategory.Q ⋙
          ((@Functor.mapDerivedCategory _ _ _ _ _ _ _ (HasDerivedCategory.standard _) (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom) _ _ _) ⋙
            (Localization.uniq (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard A)) (@DerivedCategory.Q _ _ _ hsmall) (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))).functor) := by
        rw [heXfun]
    _ ≅ ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙ (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))) ⋙
        (Localization.uniq (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard A)) (@DerivedCategory.Q _ _ _ hsmall) (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))).functor :=
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight hfact _
    _ ≅ ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) :=
      Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _
          (Localization.compUniqFunctor (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard A))
            (@DerivedCategory.Q _ _ _ hsmall) (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)))

/-- Total left derived pullback along a slice projection agrees with any slice
restriction functor that is a lift of degreewise restriction to the slice. -/
private theorem sliceTotalLeftPullbackIso {D : Type (u + 1)} [Category.{u + 1} D]
    [HasPullbacks D] {KD : GrothendieckTopology D}
    [KD.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify KD AddCommGrpCat.{u + 1}]
    [KD.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (U : D)
    [HasWeakSheafify (KD.over U) AddCommGrpCat.{u + 1}]
    [(KD.over U).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [(KD.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    {R : Sheaf KD CommRingCat.{u + 1}}
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (R.over U)))]
    (r : Sheaf.RingedToposMorphism R (R.over U))
    (hMod : Sheaf.modulePullback R (R.over U) r ≅
      SheafOfModules.overFunctor (ringCatSheaf R) U)
    (Sring : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf R)) ⥤
      DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (R.over U))))
    (hSringQ : ∀ Cpx : CochainComplex (SheafOfModules.{u + 1} (ringCatSheaf R)) ℤ,
      Nonempty (Sring.obj (DerivedCategory.Q.obj Cpx) ≅
        DerivedCategory.Q.obj
          (((SheafOfModules.overFunctor (ringCatSheaf R) U).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj Cpx)))
    (Z : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf R))) :
    Nonempty ((CategoryTheory.Sheaf.ringedToposTotalLeftPullback R (R.over U) r).obj Z ≅
      Sring.obj Z) := by
  classical
  let K := DerivedCategory.Q.objPreimage Z
  have hK : DerivedCategory.Q.obj K ≅ Z := DerivedCategory.Q.objObjPreimageIso Z
  obtain ⟨res⟩ := (FlatKResolution.exists R).1 K
  obtain ⟨hAdd, hDerived, e, -⟩ :=
    CategoryTheory.Sheaf.ringedToposTotalLeftPullback_flatKResolution_comparison R (R.over U) r
  haveI := hAdd
  haveI : ((SheafOfModules.overFunctor (ringCatSheaf R) U :
      SheafOfModules.{u + 1} (ringCatSheaf R) ⥤
        SheafOfModules.{u + 1} ((ringCatSheaf R).over U))).Additive := inferInstance
  haveI : ((SheafOfModules.overFunctor (ringCatSheaf R) U :
      SheafOfModules.{u + 1} (ringCatSheaf R) ⥤
        SheafOfModules.{u + 1} ((ringCatSheaf R).over U))).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_additive _
  have hLF : CategoryTheory.Sheaf.ringedToposTotalLeftPullback R (R.over U) r =
      @Functor.totalLeftDerived _ _ _ _ _ _
        ((@Functor.mapHomotopyCategory _ _ _ _ _ _ _ (Sheaf.modulePullback R (R.over U) r)
          hAdd (ComplexShape.up ℤ)) ⋙ DerivedCategory.Qh)
        DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{u + 1} (ringCatSheaf R)) (ComplexShape.up ℤ))
        _ hDerived := by
    unfold CategoryTheory.Sheaf.ringedToposTotalLeftPullback
    apply Functor.totalLeftDerived.congr_simp
    · rfl
    · rfl
    · rfl
  refine ⟨?_⟩
  calc (CategoryTheory.Sheaf.ringedToposTotalLeftPullback R (R.over U) r).obj Z
      ≅ (@Functor.totalLeftDerived _ _ _ _ _ _
          ((@Functor.mapHomotopyCategory _ _ _ _ _ _ _ (Sheaf.modulePullback R (R.over U) r)
            hAdd (ComplexShape.up ℤ)) ⋙ DerivedCategory.Qh)
          DerivedCategory.Qh
          (HomotopyCategory.quasiIso (SheafOfModules.{u + 1} (ringCatSheaf R)) (ComplexShape.up ℤ))
          _ hDerived).obj
        ((DerivedCategory.Qh (C := SheafOfModules.{u + 1} (ringCatSheaf R))).obj
          ((HomotopyCategory.quotient (SheafOfModules.{u + 1} (ringCatSheaf R))
            (ComplexShape.up ℤ)).obj K)) := by
        rw [hLF]
        apply Iso.symm
        apply Functor.mapIso
        exact (DerivedCategory.quotientCompQhIso _).app K ≪≫ hK
    _ ≅ ((Sheaf.modulePullback R (R.over U) r).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          (HomotopyCategory.quotient (SheafOfModules.{u + 1} (ringCatSheaf (R.over U)))
            (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)).obj res.P := e K res
    _ ≅ DerivedCategory.Q.obj
          (((Sheaf.modulePullback R (R.over U) r).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj res.P) :=
        (DerivedCategory.quotientCompQhIso _).app _
    _ ≅ DerivedCategory.Q.obj
          (((SheafOfModules.overFunctor (ringCatSheaf R) U).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj res.P) := by
        haveI : ((SheafOfModules.overFunctor (ringCatSheaf R) U :
            SheafOfModules.{u + 1} (ringCatSheaf R) ⥤
              SheafOfModules.{u + 1} ((ringCatSheaf R).over U))).PreservesZeroMorphisms :=
          Functor.preservesZeroMorphisms_of_additive _
        haveI : ((Sheaf.modulePullback R (R.over U) r):
            SheafOfModules.{u + 1} (ringCatSheaf R) ⥤
              SheafOfModules.{u + 1} (ringCatSheaf (R.over U))).PreservesZeroMorphisms :=
          Functor.preservesZeroMorphisms_of_additive _
        apply DerivedCategory.Q.mapIso
        exact HomologicalComplex.Hom.isoOfComponents (fun i => hMod.app (res.P.X i))
          (fun i j _ => (hMod.hom.naturality (res.P.d i j)).symm)
    _ ≅ DerivedCategory.Q.obj
          (((SheafOfModules.overFunctor (ringCatSheaf R) U).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K) := by
        haveI : QuasiIso res.toK := res.quasi_iso
        haveI : ((SheafOfModules.overFunctor (ringCatSheaf R) U :
            SheafOfModules.{u + 1} (ringCatSheaf R) ⥤
              SheafOfModules.{u + 1} ((ringCatSheaf R).over U))).PreservesHomology := by
          have hExact := sliceModuleRestriction_exact (ringCatSheaf R) U
          letI : PreservesFiniteLimits
              ((SheafOfModules.overFunctor (ringCatSheaf R) U :
                SheafOfModules.{u + 1} (ringCatSheaf R) ⥤
                  SheafOfModules.{u + 1} ((ringCatSheaf R).over U))) :=
            hExact.1.1
          letI : PreservesFiniteColimits
              ((SheafOfModules.overFunctor (ringCatSheaf R) U :
                SheafOfModules.{u + 1} (ringCatSheaf R) ⥤
                  SheafOfModules.{u + 1} ((ringCatSheaf R).over U))) :=
            hExact.1.2
          exact Functor.preservesHomology_of_preservesEpis_and_kernels _
        have hQI : QuasiIso
            ((((SheafOfModules.overFunctor (ringCatSheaf R) U :
                SheafOfModules.{u + 1} (ringCatSheaf R) ⥤
                  SheafOfModules.{u + 1} ((ringCatSheaf R).over U))).mapHomologicalComplex
              (ComplexShape.up ℤ)).map res.toK) := inferInstance
        have hIso : IsIso ((@DerivedCategory.Q _ _ _
            (inferInstanceAs (@HasDerivedCategory.{u + 1}
              (SheafOfModules.{u + 1} (ringCatSheaf (R.over U))) _ _))).map
            ((((SheafOfModules.overFunctor (ringCatSheaf R) U :
                SheafOfModules.{u + 1} (ringCatSheaf R) ⥤
                  SheafOfModules.{u + 1} ((ringCatSheaf R).over U))).mapHomologicalComplex
              (ComplexShape.up ℤ)).map res.toK)) :=
          (DerivedCategory.isIso_Q_map_iff_quasiIso
            (SheafOfModules.{u + 1} (ringCatSheaf (R.over U))) _).mpr hQI
        exact @asIso _ _ _ _ _ hIso
    _ ≅ Sring.obj Z :=
        (Classical.choice (hSringQ K)).symm ≪≫ Sring.mapIso hK


@[blueprint "HodgeAtoms.Stack.restrictScalarsIso_isFiniteLocallyFree"]
theorem restrictScalarsIso_isFiniteLocallyFree {D : Type (u + 1)} [Category.{u + 1} D] [HasPullbacks D]
      {KD : GrothendieckTopology D}
      [KD.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
      [HasWeakSheafify KD AddCommGrpCat.{u + 1}] [KD.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
      [∀ Z : D, HasWeakSheafify (KD.over Z) AddCommGrpCat.{u + 1}]
      [∀ Z : D, (KD.over Z).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
      {R1 R2 : Sheaf KD RingCat.{u + 1}} (eR : R1 ≅ R2) (M : SheafOfModules.{u + 1} R2)
      (hM : SheafOfModules.isFiniteLocallyFree R2 M) :
      SheafOfModules.isFiniteLocallyFree R1
        ((SheafOfModules.restrictScalars.{u + 1} eR.hom).obj M):= by

  have overIso : ∀ (X : D), Nonempty
      ((SheafOfModules.restrictScalars.{u + 1}
          ((KD.overPullback RingCat.{u + 1} X).map eR.hom)).obj (M.over X) ≅
        ((SheafOfModules.restrictScalars.{u + 1} eR.hom).obj M).over X) := by
    intro X
    refine ⟨(SheafOfModules.fullyFaithfulForget _).preimageIso ?_⟩
    refine PresheafOfModules.isoMk (fun _V => ?_) ?_
    · exact CategoryTheory.eqToIso rfl
    · intro V W g
      rfl
  have freeIso : ∀ (X : D) (I : Type (u + 1)), Nonempty
      (SheafOfModules.free (R := (KD.overPullback RingCat.{u + 1} X).obj R1) I ≅
        (SheafOfModules.restrictScalars.{u + 1}
          ((KD.overPullback RingCat.{u + 1} X).map eR.hom)).obj
          (SheafOfModules.free (R := (KD.overPullback RingCat.{u + 1} X).obj R2) I)) := by
    intro X I
    let e := (KD.overPullback RingCat.{u + 1} X).mapIso eR
    haveI : (SheafOfModules.restrictScalars.{u + 1}
        ((KD.overPullback RingCat.{u + 1} X).map eR.hom)).IsEquivalence :=
      (sheafRestrictEquiv e).isEquivalence_functor
    refine ⟨SheafOfModules.mapFreeIso _ I ?_⟩
    let f := SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 (Over X))
      (S := (KD.overPullback RingCat.{u + 1} X).obj R1)
      (R := (KD.overPullback RingCat.{u + 1} X).obj R2)
      ((KD.overPullback RingCat.{u + 1} X).map eR.hom)
    exact (SheafOfModules.fullyFaithfulForget _).preimageIso
      (PresheafOfModules.isoMk
        (fun V => (ModuleCat.restrictScalarsIsoOfEquiv
          (ringEquivAt ((sheafToPresheaf (KD.over X) RingCat.{u + 1}).mapIso e) V)).symm)
        (by intro V W g; exact f.val.naturality g))
  have hLocFree : SheafOfModules.isLocallyFree R1
      ((SheafOfModules.restrictScalars.{u + 1} eR.hom).obj M) := by
    obtain ⟨q, hq⟩ := hM.1.exists_isLocallyFreeData
    haveI := hq
    let q' : ((SheafOfModules.restrictScalars.{u + 1} eR.hom).obj M).LocalGeneratorsData.{u + 1} := {
      I := q.I
      X := q.X
      coversTop := q.coversTop
      generators := fun i =>
        (SheafOfModules.free.generatingSections
          (R := (KD.overPullback RingCat.{u + 1} (q.X i)).obj R1) ((q.generators i).I)).equivOfIso
          ((Classical.choice (freeIso (q.X i) ((q.generators i).I))) ≪≫
           (SheafOfModules.restrictScalars.{u + 1}
             ((KD.overPullback RingCat.{u + 1} (q.X i)).map eR.hom)).mapIso
             (asIso (q.generators i).π) ≪≫
           (Classical.choice (overIso (q.X i)))) }
    have hq' : q'.IsLocallyFreeData := ⟨fun _i => inferInstance⟩
    haveI := hq'
    exact q'.isLocallyFree
  have hFinPres : SheafOfModules.isFinitePresentation R1
      ((SheafOfModules.restrictScalars.{u + 1} eR.hom).obj M) := by
    haveI : SheafOfModules.IsFinitePresentation M := hM.2
    obtain ⟨qd, hqd⟩ := SheafOfModules.IsFinitePresentation.exists_quasicoherentData M
    haveI : qd.IsFinitePresentation := hqd
    refine SheafOfModules.IsFinitePresentation.mk ⟨{
      I := qd.I
      X := qd.X
      coversTop := qd.coversTop
      presentation := fun i =>
        (letI : (SheafOfModules.restrictScalars.{u + 1}
            ((KD.overPullback RingCat.{u + 1} (qd.X i)).map eR.hom)).IsEquivalence :=
          (sheafRestrictEquiv ((KD.overPullback RingCat.{u + 1} (qd.X i)).mapIso eR)).isEquivalence_functor
        ((qd.presentation i).map _
          (Stacks.SheafOfModules.ChangeOfRings.unitRestrictScalarsIso
            ((KD.overPullback RingCat.{u + 1} (qd.X i)).map eR.hom))).ofIsIso
          (Classical.choice (overIso (qd.X i))).hom) }, ?_⟩
    refine { isFinite_presentation := fun i => ?_ }
    haveI := (Classical.choice (overIso (qd.X i))).isIso_hom
    exact inferInstance
  exact (ObjectProperty.prop_inf_iff
        (SheafOfModules.isLocallyFree R1) (SheafOfModules.isFinitePresentation R1)
        ((SheafOfModules.restrictScalars.{u + 1} eR.hom).obj M)).mpr ⟨hLocFree, hFinPres⟩


/-- Restriction of scalars along a ring isomorphism, derived, computed on a
complex that is itself a restriction of scalars. -/
private theorem mapDerivedRestrictScalarsInvComp {D : Type (u + 1)} [Category.{u + 1} D]
    {KD : GrothendieckTopology D}
    [∀ Z : D, HasWeakSheafify (KD.over Z) AddCommGrpCat.{u + 1}]
    [∀ Z : D, (KD.over Z).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R1 R2 : Sheaf KD RingCat.{u + 1}} (e : R1 ≅ R2)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} R1)]
    [HasDerivedCategory.{u + 2} (SheafOfModules.{u + 1} R2)]
    (K : CochainComplex (SheafOfModules.{u + 1} R1) ℤ) :
    Nonempty (((SheafOfModules.restrictScalars.{u + 1} e.hom).mapDerivedCategory).obj
        (DerivedCategory.Q.obj
          (((SheafOfModules.restrictScalars.{u + 1} e.inv).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K)) ≅ DerivedCategory.Q.obj K) := by
  haveI : PreservesFiniteLimits (SheafOfModules.restrictScalars.{u + 1} e.hom) :=
    (sheafRestrictEquivalence e).2.1
  haveI : PreservesFiniteColimits (SheafOfModules.restrictScalars.{u + 1} e.hom) :=
    (sheafRestrictEquivalence e).2.2
  haveI : PreservesFiniteLimits (SheafOfModules.restrictScalars.{u + 1} e.inv) :=
    (sheafRestrictEquivalence e.symm).2.1
  haveI : PreservesFiniteColimits (SheafOfModules.restrictScalars.{u + 1} e.inv) :=
    (sheafRestrictEquivalence e.symm).2.2
  have hcomp : ((SheafOfModules.restrictScalars.{u + 1} e.inv).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙
      (SheafOfModules.restrictScalars.{u + 1} e.hom).mapHomologicalComplex
        (ComplexShape.up ℤ)) ≅ 𝟭 (CochainComplex (SheafOfModules.{u + 1} R1) ℤ) :=
    Functor.mapHomologicalComplexCompIso (Iso.refl _) (ComplexShape.up ℤ) ≪≫
      NatIso.mapHomologicalComplex (sheafRestrictEquiv e).counitIso (ComplexShape.up ℤ) ≪≫
      Functor.mapHomologicalComplexIdIso _ _
  exact ⟨(Functor.mapDerivedCategoryFactors _).app _ ≪≫
    DerivedCategory.Q.mapIso (hcomp.app K)⟩

/-- Slice restriction commutes with derived restriction of scalars along the
structure-sheaf comparison and with the étale derived-module equivalence. -/
theorem sliceDerivedCommutes {D : Type (u + 1)} [Category.{u + 1} D]
    [HasPullbacks D] {KD : GrothendieckTopology D}
    [∀ Z : D, HasWeakSheafify (KD.over Z) AddCommGrpCat.{u + 1}]
    [∀ Z : D, (KD.over Z).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {Rs Rr : Sheaf KD RingCat.{u + 1}} (c : Rr ≅ Rs) (U : D)
    [HasDerivedCategory (SheafOfModules.{u + 1} Rs)]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} Rr)]
    [HasDerivedCategory (SheafOfModules.{u + 1} (Rs.over U))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (Rr.over U))]
    (e : DerivedCategory (SheafOfModules.{u + 1} Rs) ≌
      DerivedCategory.{u + 1} (SheafOfModules.{u + 1} Rr))
    (hecompQ : (DerivedCategory.Q ⋙ e.functor) ≅
      ((SheafOfModules.restrictScalars.{u + 1} c.hom).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q))
    (Sstruct : DerivedCategory (SheafOfModules.{u + 1} Rs) ⥤
      DerivedCategory (SheafOfModules.{u + 1} (Rs.over U)))
    (Sring : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} Rr) ⥤
      DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (Rr.over U)))
    (hSstructQ : ∀ Cpx : CochainComplex (SheafOfModules.{u + 1} Rs) ℤ,
      Nonempty (Sstruct.obj (DerivedCategory.Q.obj Cpx) ≅
        DerivedCategory.Q.obj
          (((SheafOfModules.overFunctor Rs U).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj Cpx)))
    (hSringQ : ∀ Cpx : CochainComplex (SheafOfModules.{u + 1} Rr) ℤ,
      Nonempty (Sring.obj (DerivedCategory.Q.obj Cpx) ≅
        DerivedCategory.Q.obj
          (((SheafOfModules.overFunctor Rr U).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj Cpx)))
    (Z : DerivedCategory (SheafOfModules.{u + 1} Rs)) :
    letI := (sheafRestrictEquivalence ((KD.overPullback RingCat.{u + 1} U).mapIso c)).2.1
    letI := (sheafRestrictEquivalence ((KD.overPullback RingCat.{u + 1} U).mapIso c)).2.2
    Nonempty (((SheafOfModules.restrictScalars.{u + 1}
        ((KD.overPullback RingCat.{u + 1} U).mapIso c).hom).mapDerivedCategory).obj
        (Sstruct.obj Z) ≅ Sring.obj (e.functor.obj Z)) := by
  classical
  haveI : PreservesFiniteLimits (SheafOfModules.restrictScalars.{u + 1}
      ((KD.overPullback RingCat.{u + 1} U).mapIso c).hom) :=
    (sheafRestrictEquivalence ((KD.overPullback RingCat.{u + 1} U).mapIso c)).2.1
  haveI : PreservesFiniteColimits (SheafOfModules.restrictScalars.{u + 1}
      ((KD.overPullback RingCat.{u + 1} U).mapIso c).hom) :=
    (sheafRestrictEquivalence ((KD.overPullback RingCat.{u + 1} U).mapIso c)).2.2
  let K := DerivedCategory.Q.objPreimage Z
  have hK : DerivedCategory.Q.obj K ≅ Z := DerivedCategory.Q.objObjPreimageIso Z
  obtain ⟨hsstruct⟩ := hSstructQ K
  obtain ⟨hsring⟩ := hSringQ
    (((SheafOfModules.restrictScalars.{u + 1} c.hom).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K)
  refine ⟨?_⟩
  calc ((SheafOfModules.restrictScalars.{u + 1}
          ((KD.overPullback RingCat.{u + 1} U).mapIso c).hom).mapDerivedCategory).obj
        (Sstruct.obj Z)
      ≅ ((SheafOfModules.restrictScalars.{u + 1}
          ((KD.overPullback RingCat.{u + 1} U).mapIso c).hom).mapDerivedCategory).obj
        (Sstruct.obj (DerivedCategory.Q.obj K)) :=
      ((SheafOfModules.restrictScalars.{u + 1}
        ((KD.overPullback RingCat.{u + 1} U).mapIso c).hom).mapDerivedCategory).mapIso
        (Sstruct.mapIso hK.symm)
    _ ≅ ((SheafOfModules.restrictScalars.{u + 1}
          ((KD.overPullback RingCat.{u + 1} U).mapIso c).hom).mapDerivedCategory).obj
        (DerivedCategory.Q.obj
          (((SheafOfModules.overFunctor Rs U).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K)) :=
      ((SheafOfModules.restrictScalars.{u + 1}
        ((KD.overPullback RingCat.{u + 1} U).mapIso c).hom).mapDerivedCategory).mapIso hsstruct
    _ ≅ DerivedCategory.Q.obj
        (((SheafOfModules.restrictScalars.{u + 1}
          ((KD.overPullback RingCat.{u + 1} U).mapIso c).hom).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
          (((SheafOfModules.overFunctor Rs U).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K)) :=
      (Functor.mapDerivedCategoryFactors _).app _
    _ ≅ DerivedCategory.Q.obj
        (((SheafOfModules.overFunctor Rr U).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
          (((SheafOfModules.restrictScalars.{u + 1} c.hom).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K)) := by
      apply DerivedCategory.Q.mapIso
      exact HomologicalComplex.Hom.isoOfComponents
        (fun i => (SheafOfModules.fullyFaithfulForget _).preimageIso
          (PresheafOfModules.isoMk (fun _ => CategoryTheory.eqToIso rfl)
            (fun V W g => rfl)))
        (fun i j _ => by ext V; rfl)
    _ ≅ Sring.obj (DerivedCategory.Q.obj
        (((SheafOfModules.restrictScalars.{u + 1} c.hom).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K)) := hsring.symm
    _ ≅ Sring.obj (e.functor.obj (DerivedCategory.Q.obj K)) :=
      Sring.mapIso (hecompQ.app K).symm
    _ ≅ Sring.obj (e.functor.obj Z) :=
      Sring.mapIso (e.functor.mapIso hK)


/-- Assemble the chart model isomorphism from the derived pullback square, the
slice model on the source chart, and the two slice transports. -/
private theorem chartModelFinal {C1 C2 C3 C4 : Type (u + 2)} {C5 C6 : Type (u + 2)}
    [Category.{u + 1, u + 2} C1] [Category.{u + 1, u + 2} C2] [Category.{u + 1, u + 2} C3]
    [Category.{u + 1, u + 2} C4] [Category.{u + 2, u + 2} C5] [Category.{u + 2, u + 2} C6]
    (Gder : C1 ⥤ C2) (Hder : C2 ⥤ C3) (Kder : C4 ⥤ C3) (Lφ : C1 ⥤ C4)
    (SringY : C4 ⥤ C3) (SstructY : C5 ⥤ C6)
    (eY : C5 ⥤ C4) (DGX : C6 ⥤ C3)
    (hReflect : ∀ (X Y : C6), Nonempty (DGX.obj X ≅ DGX.obj Y) → Nonempty (X ≅ Y))
    (Z : C1) (E : C5) (FbQ : C2) (W : C3) (Gobj : C6)
    (hSquare : Gder ⋙ Hder ≅ Lφ ⋙ Kder)
    (hH : Nonempty (Hder.obj FbQ ≅ W))
    (hGder : Nonempty (Gder.obj Z ≅ FbQ))
    (hSringY : Nonempty (SringY.obj (Lφ.obj Z) ≅ W))
    (hTransportY : Nonempty (DGX.obj (SstructY.obj E) ≅
      SringY.obj (eY.obj E)))
    (hE : Nonempty (eY.obj E ≅ Lφ.obj Z))
    (hDGQ : Nonempty (DGX.obj Gobj ≅ W)) :
    Nonempty (SstructY.obj E ≅ Gobj) := by
  obtain ⟨hH'⟩ := hH
  obtain ⟨hG⟩ := hGder
  obtain ⟨hS⟩ := hSringY
  obtain ⟨hT⟩ := hTransportY
  obtain ⟨hE'⟩ := hE
  obtain ⟨hD⟩ := hDGQ
  exact hReflect _ _ ⟨hT ≪≫ SringY.mapIso hE' ≪≫ hS ≪≫ hD.symm⟩

/-- Derived restriction of scalars along a ring isomorphism reflects
isomorphisms. -/
private theorem mapDerivedRestrictScalarsReflect {D : Type (u + 1)} [Category.{u + 1} D]
    {KD : GrothendieckTopology D}
    [∀ Z : D, HasWeakSheafify (KD.over Z) AddCommGrpCat.{u + 1}]
    [∀ Z : D, (KD.over Z).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R1 R2 : Sheaf KD RingCat.{u + 1}} (e : R1 ≅ R2)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} R1)]
    [HasDerivedCategory.{u + 2} (SheafOfModules.{u + 1} R2)]
    (X Y : DerivedCategory (SheafOfModules.{u + 1} R2))
    (h : Nonempty (((SheafOfModules.restrictScalars.{u + 1} e.hom).mapDerivedCategory).obj X ≅
      ((SheafOfModules.restrictScalars.{u + 1} e.hom).mapDerivedCategory).obj Y)) :
    Nonempty (X ≅ Y) := by
  haveI : PreservesFiniteLimits (SheafOfModules.restrictScalars.{u + 1} e.hom) :=
    (sheafRestrictEquivalence e).2.1
  haveI : PreservesFiniteColimits (SheafOfModules.restrictScalars.{u + 1} e.hom) :=
    (sheafRestrictEquivalence e).2.2
  haveI : PreservesFiniteLimits (SheafOfModules.restrictScalars.{u + 1} e.inv) :=
    (sheafRestrictEquivalence e.symm).2.1
  haveI : PreservesFiniteColimits (SheafOfModules.restrictScalars.{u + 1} e.inv) :=
    (sheafRestrictEquivalence e.symm).2.2
  have hcompIso : ((SheafOfModules.restrictScalars.{u + 1} e.hom).mapDerivedCategory) ⋙
        ((SheafOfModules.restrictScalars.{u + 1} e.inv).mapDerivedCategory) ≅
      𝟭 (DerivedCategory (SheafOfModules.{u + 1} R2)) :=
    (Functor.mapDerivedCategoryCompIso (SheafOfModules.restrictScalars.{u + 1} e.hom)
      (SheafOfModules.restrictScalars.{u + 1} e.inv)) ≪≫
      NatIso.mapDerivedCategory (sheafRestrictEquiv e).unitIso.symm ≪≫
      Functor.mapDerivedCategoryIdIso _
  obtain ⟨hiso⟩ := h
  exact ⟨(hcompIso.app X).symm ≪≫
    ((SheafOfModules.restrictScalars.{u + 1} e.inv).mapDerivedCategory).mapIso hiso ≪≫
    (hcompIso.app Y)⟩

private theorem etaleChartModelFinal
    {X Y : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (P : DerivedCategory (SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)))
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (a b : ℤ)
    (F : CochainComplex (SheafOfModules.{u + 1} ((structureSheaf X.toSchPseudofunctor).over U)) ℤ)
    (hFzero : ∀ n : ℤ, (n < a ∨ b < n) → IsZero (F.X n))
    (hFfree : ∀ n : ℤ, a ≤ n → n ≤ b →
      SheafOfModules.isFiniteLocallyFree ((structureSheaf X.toSchPseudofunctor).over U) (F.X n))
    (hFmodel : Nonempty ((Localization.lift
      (((SheafOfModules.overFunctor.{u + 1} (structureSheaf X.toSchPseudofunctor) U).mapHomologicalComplex
        (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q)
      (sliceRestriction_inverts_quasiIso X.toSchPseudofunctor U) DerivedCategory.Q).obj P ≅
        DerivedCategory.Q.obj F))
    (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (rEt : Sheaf.RingedToposMorphism (structureSheafCommRing X.toSchPseudofunctor)
      ((structureSheafCommRing X.toSchPseudofunctor).over U))
    (rFl : Sheaf.RingedToposMorphism (structureSheafCommRing Y.toSchPseudofunctor)
      ((structureSheafCommRing Y.toSchPseudofunctor).over V))
    (ψ : Sheaf.RingedToposMorphism ((structureSheafCommRing X.toSchPseudofunctor).over U)
      ((structureSheafCommRing Y.toSchPseudofunctor).over V))
    (square : Sheaf.RingedToposMorphism.Iso (rEt.comp ψ)
      ((inducedEtaleRingedToposMorphism g hX hY).comp rFl))
    (hModEt : Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        ((structureSheafCommRing X.toSchPseudofunctor).over U) rEt ≅
      SheafOfModules.overFunctor (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) U)
    (hModFl : Sheaf.modulePullback (structureSheafCommRing Y.toSchPseudofunctor)
        ((structureSheafCommRing Y.toSchPseudofunctor).over V) rFl ≅
      SheafOfModules.overFunctor (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) V)
    (Fb : CochainComplex (SheafOfModules.{u + 1}
      ((ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).over U)) ℤ)
    (hFbDef : Fb = ((SheafOfModules.restrictScalars.{u + 1}
      (((etaleTopology X.toSchPseudofunctor).overPullback RingCat.{u + 1} U).mapIso
        (structureSheafComparison X)).hom).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj F)
    (hFbzero : ∀ n : ℤ, (n < a ∨ b < n) → IsZero (Fb.X n))
    (hFbFree : ∀ n : ℤ, a ≤ n → n ≤ b →
      SheafOfModules.isFiniteLocallyFree
        ((ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).over U) (Fb.X n)) :
  let RX := structureSheafCommRing X.toSchPseudofunctor
  let AX := SheafOfModules.{u + 1} (ringCatSheaf RX)
  letI := derivedSheafLocallySmall (ringCatSheaf RX)
  letI : HasDerivedCategory.{u + 1} AX :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso AX (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard AX))
  let RY := structureSheafCommRing Y.toSchPseudofunctor
  let AY := SheafOfModules.{u + 1} (ringCatSheaf RY)
  letI := derivedSheafLocallySmall (ringCatSheaf RY)
  letI : HasDerivedCategory.{u + 1} AY :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso AY (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard AY))
  let eX := etaleDerivedModuleEquivalence X hX
  let eY := etaleDerivedModuleEquivalence Y hY
  let E := eY.inverse.obj ((dmStackDerivedPullback g hX hY).obj (eX.functor.obj P))
  let φ := inducedEtaleRingedToposMorphism g hX hY
  let cX := structureSheafComparison X
  let cY := structureSheafComparison Y
  let cXover : (ringCatSheaf RX).over U ≅ (structureSheaf X.toSchPseudofunctor).over U :=
    ((etaleTopology X.toSchPseudofunctor).overPullback RingCat.{u + 1} U).mapIso cX
  let cYover : (ringCatSheaf RY).over V ≅ (structureSheaf Y.toSchPseudofunctor).over V :=
    ((etaleTopology Y.toSchPseudofunctor).overPullback RingCat.{u + 1} V).mapIso cY
  let GXslice := SheafOfModules.restrictScalars.{u + 1} cXover.hom
  let GYsliceInv := SheafOfModules.restrictScalars.{u + 1} cYover.inv
  letI : Abelian (SheafOfModules.{u + 1} (ringCatSheaf (RX.over U))) :=
    inferInstanceAs (Abelian (SheafOfModules.{u + 1} ((ringCatSheaf RX).over U)))
  letI : Abelian (SheafOfModules.{u + 1} (ringCatSheaf (RY.over V))) :=
    inferInstanceAs (Abelian (SheafOfModules.{u + 1} ((ringCatSheaf RY).over V)))
  letI : Abelian (SheafOfModules.{u + 1} ((ringCatSheaf RX).over U)) :=
    inferInstanceAs (Abelian (SheafOfModules.{u + 1} (ringCatSheaf (RX.over U))))
  letI : Abelian (SheafOfModules.{u + 1} ((ringCatSheaf RY).over V)) :=
    inferInstanceAs (Abelian (SheafOfModules.{u + 1} (ringCatSheaf (RY.over V))))
  letI hderRXslice : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (RX.over U))) := by
    letI := derivedSheafLocallySmall (ringCatSheaf (RX.over U))
    exact MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  letI hderRYslice : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (RY.over V))) := by
    letI := derivedSheafLocallySmall (ringCatSheaf (RY.over V))
    exact MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  letI hderRXover : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} ((ringCatSheaf RX).over U)) := by
    letI := derivedSheafLocallySmall ((ringCatSheaf RX).over U)
    exact MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  letI hderRYover : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} ((ringCatSheaf RY).over V)) := by
    letI := derivedSheafLocallySmall ((ringCatSheaf RY).over V)
    exact MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  letI : (CategoryTheory.Sheaf.modulePullback (RX.over U) (RY.over V) ψ).Additive :=
    (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso
      (RX.over U) (RY.over V) ψ).choose
  let Gring := ((CategoryTheory.Sheaf.modulePullback (RX.over U) (RY.over V) ψ).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj Fb
  let G := (GYsliceInv.mapHomologicalComplex (ComplexShape.up ℤ)).obj Gring
  Nonempty ((Localization.lift
    (((SheafOfModules.overFunctor.{u + 1} (structureSheaf Y.toSchPseudofunctor) V).mapHomologicalComplex
      (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q)
    (sliceRestriction_inverts_quasiIso Y.toSchPseudofunctor V) DerivedCategory.Q).obj E ≅
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _)).obj G) := by
  classical

  letI : Abelian (SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)) := inferInstance
  letI : Abelian (SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor)) := inferInstance
  letI : Abelian (SheafOfModules.{u + 1} ((structureSheaf X.toSchPseudofunctor).over U)) :=
    inferInstance
  letI : Abelian (SheafOfModules.{u + 1} ((structureSheaf Y.toSchPseudofunctor).over V)) :=
    inferInstance
  letI : Abelian (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :=
    inferInstance
  letI : Abelian (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))) :=
    inferInstance
  let RX := structureSheafCommRing X.toSchPseudofunctor
  let AX := SheafOfModules.{u + 1} (ringCatSheaf RX)
  letI := derivedSheafLocallySmall (ringCatSheaf RX)
  letI : HasDerivedCategory.{u + 1} AX :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso AX (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard AX))
  let RY := structureSheafCommRing Y.toSchPseudofunctor
  let AY := SheafOfModules.{u + 1} (ringCatSheaf RY)
  letI := derivedSheafLocallySmall (ringCatSheaf RY)
  letI : HasDerivedCategory.{u + 1} AY :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso AY (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard AY))
  let eX := etaleDerivedModuleEquivalence X hX
  let eY := etaleDerivedModuleEquivalence Y hY
  let E := eY.inverse.obj ((dmStackDerivedPullback g hX hY).obj (eX.functor.obj P))
  let φ := inducedEtaleRingedToposMorphism g hX hY
  let cX := structureSheafComparison X
  let cY := structureSheafComparison Y
  let cXover : (ringCatSheaf RX).over U ≅ (structureSheaf X.toSchPseudofunctor).over U :=
    ((etaleTopology X.toSchPseudofunctor).overPullback RingCat.{u + 1} U).mapIso cX
  let cYover : (ringCatSheaf RY).over V ≅ (structureSheaf Y.toSchPseudofunctor).over V :=
    ((etaleTopology Y.toSchPseudofunctor).overPullback RingCat.{u + 1} V).mapIso cY
  let GXslice := SheafOfModules.restrictScalars.{u + 1} cXover.hom
  let GYsliceInv := SheafOfModules.restrictScalars.{u + 1} cYover.inv
  letI : Abelian (SheafOfModules.{u + 1} (ringCatSheaf (RX.over U))) :=
    inferInstanceAs (Abelian (SheafOfModules.{u + 1} ((ringCatSheaf RX).over U)))
  letI : Abelian (SheafOfModules.{u + 1} (ringCatSheaf (RY.over V))) :=
    inferInstanceAs (Abelian (SheafOfModules.{u + 1} ((ringCatSheaf RY).over V)))
  letI : Abelian (SheafOfModules.{u + 1} ((ringCatSheaf RX).over U)) :=
    inferInstanceAs (Abelian (SheafOfModules.{u + 1} (ringCatSheaf (RX.over U))))
  letI : Abelian (SheafOfModules.{u + 1} ((ringCatSheaf RY).over V)) :=
    inferInstanceAs (Abelian (SheafOfModules.{u + 1} (ringCatSheaf (RY.over V))))
  letI hderRXslice : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (RX.over U))) := by
    letI := derivedSheafLocallySmall (ringCatSheaf (RX.over U))
    exact MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  letI hderRYslice : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (RY.over V))) := by
    letI := derivedSheafLocallySmall (ringCatSheaf (RY.over V))
    exact MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  letI hderRXover : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} ((ringCatSheaf RX).over U)) := by
    letI := derivedSheafLocallySmall ((ringCatSheaf RX).over U)
    exact MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  letI hderRYover : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} ((ringCatSheaf RY).over V)) := by
    letI := derivedSheafLocallySmall ((ringCatSheaf RY).over V)
    exact MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  letI : (CategoryTheory.Sheaf.modulePullback (RX.over U) (RY.over V) ψ).Additive :=
    (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso
      (RX.over U) (RY.over V) ψ).choose
  let Gring := ((CategoryTheory.Sheaf.modulePullback (RX.over U) (RY.over V) ψ).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj Fb
  let G := (GYsliceInv.mapHomologicalComplex (ComplexShape.up ℤ)).obj Gring
  letI : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks X.toSchPseudofunctor
  letI : HasPullbacks (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :=
    etaleSite_hasPullbacks Y.toSchPseudofunctor
  let Lφ := dmStackDerivedPullback g hX hY
  let Gder := CategoryTheory.Sheaf.ringedToposTotalLeftPullback RX (RX.over U) rEt
  let Hder := CategoryTheory.Sheaf.ringedToposTotalLeftPullback (RX.over U) (RY.over V) ψ
  let Kder := CategoryTheory.Sheaf.ringedToposTotalLeftPullback RY (RY.over V) rFl
  have hSquare : Gder ⋙ Hder ≅ Lφ ⋙ Kder :=
    ringedToposDerivedPullbackSquareIso φ ψ rEt rFl (ringedToposIsoSymm square)
  have hRingInvX : (HomologicalComplex.quasiIso AX (ComplexShape.up ℤ)).IsInvertedBy
      (((SheafOfModules.overFunctor (ringCatSheaf RX) U).mapHomologicalComplex
        (ComplexShape.up ℤ)) ⋙ (@DerivedCategory.Q _ _ _ hderRXslice)) := by
    intro K L f hf
    change IsIso (DerivedCategory.Q.map
      (((SheafOfModules.overFunctor (ringCatSheaf RX) U).mapHomologicalComplex
        (ComplexShape.up ℤ)).map f))
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
    haveI : QuasiIso f := (HomologicalComplex.mem_quasiIso_iff f).mp hf
    haveI : (SheafOfModules.overFunctor (ringCatSheaf RX) U).PreservesHomology := by
      have hExact := sliceModuleRestriction_exact (ringCatSheaf RX) U
      letI : PreservesFiniteLimits (SheafOfModules.overFunctor (ringCatSheaf RX) U) :=
        hExact.1.1
      letI : PreservesFiniteColimits (SheafOfModules.overFunctor (ringCatSheaf RX) U) :=
        hExact.1.2
      exact Functor.preservesHomology_of_preservesEpis_and_kernels _
    exact inferInstance
  have hRingInvY : (HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)).IsInvertedBy
      (((SheafOfModules.overFunctor (ringCatSheaf RY) V).mapHomologicalComplex
        (ComplexShape.up ℤ)) ⋙ (@DerivedCategory.Q _ _ _ hderRYslice)) := by
    intro K L f hf
    change IsIso (DerivedCategory.Q.map
      (((SheafOfModules.overFunctor (ringCatSheaf RY) V).mapHomologicalComplex
        (ComplexShape.up ℤ)).map f))
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
    haveI : QuasiIso f := (HomologicalComplex.mem_quasiIso_iff f).mp hf
    haveI : (SheafOfModules.overFunctor (ringCatSheaf RY) V).PreservesHomology := by
      have hExact := sliceModuleRestriction_exact (ringCatSheaf RY) V
      letI : PreservesFiniteLimits (SheafOfModules.overFunctor (ringCatSheaf RY) V) :=
        hExact.1.1
      letI : PreservesFiniteColimits (SheafOfModules.overFunctor (ringCatSheaf RY) V) :=
        hExact.1.2
      exact Functor.preservesHomology_of_preservesEpis_and_kernels _
    exact inferInstance
  let SringX : DerivedCategory.{u + 1} AX ⥤
      DerivedCategory (SheafOfModules.{u + 1} ((ringCatSheaf RX).over U)) :=
    Localization.lift
      (((SheafOfModules.overFunctor (ringCatSheaf RX) U).mapHomologicalComplex
        (ComplexShape.up ℤ)) ⋙ (@DerivedCategory.Q _ _ _ hderRXslice)) hRingInvX
      DerivedCategory.Q
  let SringY : DerivedCategory.{u + 1} AY ⥤
      DerivedCategory (SheafOfModules.{u + 1} ((ringCatSheaf RY).over V)) :=
    Localization.lift
      (((SheafOfModules.overFunctor (ringCatSheaf RY) V).mapHomologicalComplex
        (ComplexShape.up ℤ)) ⋙ (@DerivedCategory.Q _ _ _ hderRYslice)) hRingInvY
      DerivedCategory.Q
  let SstructX : DerivedCategory (SheafOfModules.{u + 1}
        (structureSheaf X.toSchPseudofunctor)) ⥤
      DerivedCategory (SheafOfModules.{u + 1}
        ((structureSheaf X.toSchPseudofunctor).over U)) :=
    Localization.lift
      (((SheafOfModules.overFunctor (structureSheaf X.toSchPseudofunctor) U).mapHomologicalComplex
        (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q)
      (sliceRestriction_inverts_quasiIso X.toSchPseudofunctor U) DerivedCategory.Q
  let SstructY : DerivedCategory (SheafOfModules.{u + 1}
        (structureSheaf Y.toSchPseudofunctor)) ⥤
      DerivedCategory (SheafOfModules.{u + 1}
        ((structureSheaf Y.toSchPseudofunctor).over V)) :=
    Localization.lift
      (((SheafOfModules.overFunctor (structureSheaf Y.toSchPseudofunctor) V).mapHomologicalComplex
        (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q)
      (sliceRestriction_inverts_quasiIso Y.toSchPseudofunctor V) DerivedCategory.Q
  haveI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso AX (ComplexShape.up ℤ))
      (((SheafOfModules.overFunctor (ringCatSheaf RX) U).mapHomologicalComplex
        (ComplexShape.up ℤ)) ⋙ (@DerivedCategory.Q _ _ _ hderRXslice)) SringX :=
    CategoryTheory.Localization.liftingLift _ _ _
  haveI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso AY (ComplexShape.up ℤ))
      (((SheafOfModules.overFunctor (ringCatSheaf RY) V).mapHomologicalComplex
        (ComplexShape.up ℤ)) ⋙ (@DerivedCategory.Q _ _ _ hderRYslice)) SringY :=
    CategoryTheory.Localization.liftingLift _ _ _
  haveI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
        (ComplexShape.up ℤ))
      (((SheafOfModules.overFunctor (structureSheaf X.toSchPseudofunctor) U).mapHomologicalComplex
        (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q) SstructX :=
    CategoryTheory.Localization.liftingLift _ _ _
  haveI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
        (ComplexShape.up ℤ))
      (((SheafOfModules.overFunctor (structureSheaf Y.toSchPseudofunctor) V).mapHomologicalComplex
        (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q) SstructY :=
    CategoryTheory.Localization.liftingLift _ _ _
  obtain ⟨heXcompQ⟩ := etaleDerivedCompQIso X hX
  obtain ⟨heYcompQ⟩ := etaleDerivedCompQIso Y hY
  have hTransportX : Nonempty (SringX.obj (eX.functor.obj P) ≅
      DerivedCategory.Q.obj Fb) := by
    obtain ⟨h1⟩ := sliceDerivedCommutes cX U eX heXcompQ SstructX SringX
      (fun Cpx => ⟨(Localization.Lifting.iso DerivedCategory.Q (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)) (ComplexShape.up ℤ)) (((SheafOfModules.overFunctor (structureSheaf X.toSchPseudofunctor) U).mapHomologicalComplex
          (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q) SstructX).app Cpx⟩)
      (fun Cpx => ⟨(Localization.Lifting.iso DerivedCategory.Q (HomologicalComplex.quasiIso AX (ComplexShape.up ℤ)) (((SheafOfModules.overFunctor (ringCatSheaf RX) U).mapHomologicalComplex
          (ComplexShape.up ℤ)) ⋙ (@DerivedCategory.Q _ _ _ hderRXslice)) SringX).app Cpx⟩) P
    obtain ⟨hFmod⟩ := hFmodel
    haveI : PreservesFiniteLimits (SheafOfModules.restrictScalars.{u + 1} cXover.hom) :=
      (sheafRestrictEquivalence cXover).2.1
    haveI : PreservesFiniteColimits (SheafOfModules.restrictScalars.{u + 1} cXover.hom) :=
      (sheafRestrictEquivalence cXover).2.2
    have hfactors : ((SheafOfModules.restrictScalars.{u + 1} cXover.hom).mapDerivedCategory).obj
        (DerivedCategory.Q.obj F) ≅ DerivedCategory.Q.obj Fb := by
      rw [hFbDef]
      exact (Functor.mapDerivedCategoryFactors
        (SheafOfModules.restrictScalars.{u + 1} cXover.hom)).app F
    exact ⟨h1.symm ≪≫
      ((SheafOfModules.restrictScalars.{u + 1} cXover.hom).mapDerivedCategory).mapIso hFmod ≪≫
      hfactors⟩
  have hTransportY : Nonempty
      (((SheafOfModules.restrictScalars.{u + 1} cYover.hom).mapDerivedCategory).obj
        (SstructY.obj E) ≅ SringY.obj (eY.functor.obj E)) :=
    sliceDerivedCommutes cY V eY heYcompQ SstructY SringY
      (fun Cpx => ⟨(Localization.Lifting.iso DerivedCategory.Q (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor)) (ComplexShape.up ℤ)) (((SheafOfModules.overFunctor (structureSheaf Y.toSchPseudofunctor) V).mapHomologicalComplex
          (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q) SstructY).app Cpx⟩)
      (fun Cpx => ⟨(Localization.Lifting.iso DerivedCategory.Q (HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)) (((SheafOfModules.overFunctor (ringCatSheaf RY) V).mapHomologicalComplex
          (ComplexShape.up ℤ)) ⋙ (@DerivedCategory.Q _ _ _ hderRYslice)) SringY).app Cpx⟩) E
  have hFbzero : ∀ n : ℤ, (n < a ∨ b < n) → IsZero (Fb.X n) := by
    intro n hn
    have h1 : Fb.X n = GXslice.obj (F.X n) := by rw [hFbDef]; rfl
    rw [h1]
    exact GXslice.map_isZero (hFzero n hn)
  have hFbFree : ∀ n : ℤ, a ≤ n → n ≤ b →
      SheafOfModules.isFiniteLocallyFree ((ringCatSheaf RX).over U) (Fb.X n) := by
    intro n ha hb
    have h1 : Fb.X n = GXslice.obj (F.X n) := by rw [hFbDef]; rfl
    rw [h1]
    exact restrictScalarsIso_isFiniteLocallyFree cXover (F.X n) (hFfree n ha hb)
  have hHiso : Nonempty (Hder.obj (DerivedCategory.Q.obj Fb) ≅
      DerivedCategory.Q.obj Gring) := by
    haveI : IsIso ((CategoryTheory.Sheaf.ringedToposPullbackCochainComparison
        (RX.over U) (RY.over V) ψ).app Fb) :=
      boundedFiniteLocallyFreeCochainComparisonIso (RX.over U) (RY.over V) ψ
        Fb a b hFbzero hFbFree
    exact ⟨asIso ((CategoryTheory.Sheaf.ringedToposPullbackCochainComparison
      (RX.over U) (RY.over V) ψ).app Fb)⟩
  have hGder : Nonempty (Gder.obj (eX.functor.obj P) ≅
      DerivedCategory.Q.obj Fb) := by
    obtain ⟨h1⟩ := sliceTotalLeftPullbackIso U rEt hModEt SringX
      (fun Cpx => ⟨(Localization.Lifting.iso DerivedCategory.Q (HomologicalComplex.quasiIso AX (ComplexShape.up ℤ)) (((SheafOfModules.overFunctor (ringCatSheaf RX) U).mapHomologicalComplex
          (ComplexShape.up ℤ)) ⋙ (@DerivedCategory.Q _ _ _ hderRXslice)) SringX).app Cpx⟩)
      (eX.functor.obj P)
    obtain ⟨h2⟩ := hTransportX
    exact ⟨h1 ≪≫ h2⟩
  have hKder : Nonempty (Kder.obj (Lφ.obj (eX.functor.obj P)) ≅
      DerivedCategory.Q.obj Gring) := by
    obtain ⟨hH⟩ := hHiso
    obtain ⟨hG⟩ := hGder
    exact ⟨(hSquare.app _).symm ≪≫ Hder.mapIso hG ≪≫ hH⟩
  letI hcatRYslice : Category.{u + 1, u + 2}
      (DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (RY.over V)))) :=
    @instCategoryDerivedCategory _ _ _ hderRYslice
  have hSringYiso : Nonempty (SringY.obj (Lφ.obj (eX.functor.obj P)) ≅
      DerivedCategory.Q.obj Gring) := by
    obtain ⟨h1⟩ := sliceTotalLeftPullbackIso V rFl hModFl SringY
      (fun Cpx => ⟨(Localization.Lifting.iso DerivedCategory.Q
        (HomologicalComplex.quasiIso AY (ComplexShape.up ℤ))
        (((SheafOfModules.overFunctor (ringCatSheaf RY) V).mapHomologicalComplex
          (ComplexShape.up ℤ)) ⋙ (@DerivedCategory.Q _ _ _ hderRYslice)) SringY).app Cpx⟩)
      (Lφ.obj (eX.functor.obj P))
    obtain ⟨hK⟩ := hKder
    exact ⟨(@Iso.symm _ hcatRYslice _ _ h1) ≪≫ hK⟩
  letI hderStructYslice : HasDerivedCategory (SheafOfModules.{u + 1} ((structureSheaf Y.toSchPseudofunctor).over V)) :=
    HasDerivedCategory.standard _
  letI : HasDerivedCategory (SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor)) :=
    HasDerivedCategory.standard _
  letI : Category.{u + 2, u + 2}
      (DerivedCategory (SheafOfModules.{u + 1} ((structureSheaf Y.toSchPseudofunctor).over V))) :=
    @instCategoryDerivedCategory _ _ _ (HasDerivedCategory.standard _)
  letI : Category.{u + 2, u + 2}
      (DerivedCategory (SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))) :=
    @instCategoryDerivedCategory _ _ _ (HasDerivedCategory.standard _)
  have hDGQ : Nonempty
      (((SheafOfModules.restrictScalars.{u + 1} cYover.hom).mapDerivedCategory).obj
        (DerivedCategory.Q.obj G) ≅ DerivedCategory.Q.obj Gring) :=
    @mapDerivedRestrictScalarsInvComp _ _ _ _ _ _ _ cYover hderRYover hderStructYslice Gring
  haveI : (sheafRestrictEquiv cYover).functor.Additive :=
    inferInstanceAs ((SheafOfModules.restrictScalars.{u + 1} cYover.hom).Additive)
  have hReflect : ∀ (X Y : DerivedCategory (SheafOfModules.{u + 1}
        ((structureSheaf Y.toSchPseudofunctor).over V))),
      Nonempty (((SheafOfModules.restrictScalars.{u + 1} cYover.hom).mapDerivedCategory).obj X ≅
        ((SheafOfModules.restrictScalars.{u + 1} cYover.hom).mapDerivedCategory).obj Y) →
      Nonempty (X ≅ Y) :=
    fun X Y h => mapDerivedRestrictScalarsReflect cYover X Y h
  exact chartModelFinal Gder Hder Kder Lφ SringY SstructY eY.functor
    ((SheafOfModules.restrictScalars.{u + 1} cYover.hom).mapDerivedCategory) hReflect
    (eX.functor.obj P) E
    (DerivedCategory.Q.obj Fb) (DerivedCategory.Q.obj Gring) (DerivedCategory.Q.obj G)
    hSquare hHiso hGder hSringYiso hTransportY ⟨eY.counitIso.app _⟩ hDGQ

/-- A fixed chart and section-pair step: a bounded finite locally free model of a complex on
the source chart yields a model for its derived pullback on a target chart that locally
factors through it, with the same cohomological bounds `[a, b]`. -/
theorem etalePerfectPullbackChartModelFixed
    {X Y : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (P : DerivedCategory (SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)))
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (hU : IsAffineEtaleObject U)
    (a b : ℤ)
    (F : CochainComplex
      (SheafOfModules.{u + 1} ((structureSheaf X.toSchPseudofunctor).over U)) ℤ)
    (hFzero : ∀ n : ℤ, (n < a ∨ b < n) → IsZero (F.X n))
    (hFfree : ∀ n : ℤ, a ≤ n → n ≤ b →
      SheafOfModules.isFiniteLocallyFree ((structureSheaf X.toSchPseudofunctor).over U) (F.X n))
    (hFmodel : Nonempty ((Localization.lift
      (((SheafOfModules.overFunctor.{u + 1} (structureSheaf X.toSchPseudofunctor) U).mapHomologicalComplex
        (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q)
      (sliceRestriction_inverts_quasiIso X.toSchPseudofunctor U) DerivedCategory.Q).obj P ≅
        DerivedCategory.Q.obj F))
    (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (hV : IsAffineEtaleObject V)
    (s : (sectionPairPresheaf g U hX hY).obj (op V)) :
    let RX := structureSheafCommRing X.toSchPseudofunctor
    let AX := SheafOfModules.{u + 1} (ringCatSheaf RX)
    letI := derivedSheafLocallySmall (ringCatSheaf RX)
    letI : HasDerivedCategory.{u + 1} AX :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso AX (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard AX))
    let RY := structureSheafCommRing Y.toSchPseudofunctor
    let AY := SheafOfModules.{u + 1} (ringCatSheaf RY)
    letI := derivedSheafLocallySmall (ringCatSheaf RY)
    letI : HasDerivedCategory.{u + 1} AY :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso AY (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard AY))
    let eX := etaleDerivedModuleEquivalence X hX
    let eY := etaleDerivedModuleEquivalence Y hY
    let E := eY.inverse.obj ((dmStackDerivedPullback g hX hY).obj (eX.functor.obj P))
    ∃ (G : CochainComplex
        (SheafOfModules.{u + 1} ((structureSheaf Y.toSchPseudofunctor).over V)) ℤ),
      (∀ n : ℤ, (n < a ∨ b < n) → IsZero (G.X n)) ∧
      (∀ n : ℤ, a ≤ n → n ≤ b →
        SheafOfModules.isFiniteLocallyFree
          ((structureSheaf Y.toSchPseudofunctor).over V) (G.X n)) ∧
      Nonempty ((Localization.lift
        (((SheafOfModules.overFunctor.{u + 1} (structureSheaf Y.toSchPseudofunctor) V).mapHomologicalComplex
          (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q)
        (sliceRestriction_inverts_quasiIso Y.toSchPseudofunctor V) DerivedCategory.Q).obj E ≅
          DerivedCategory.Q.obj G) := by
  classical
  let RX := structureSheafCommRing X.toSchPseudofunctor
  let AX := SheafOfModules.{u + 1} (ringCatSheaf RX)
  letI := derivedSheafLocallySmall (ringCatSheaf RX)
  letI : HasDerivedCategory.{u + 1} AX :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso AX (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard AX))
  let RY := structureSheafCommRing Y.toSchPseudofunctor
  let AY := SheafOfModules.{u + 1} (ringCatSheaf RY)
  letI := derivedSheafLocallySmall (ringCatSheaf RY)
  letI : HasDerivedCategory.{u + 1} AY :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso AY (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard AY))
  let eX := etaleDerivedModuleEquivalence X hX
  let eY := etaleDerivedModuleEquivalence Y hY
  let E := eY.inverse.obj ((dmStackDerivedPullback g hX hY).obj (eX.functor.obj P))
  let φ := inducedEtaleRingedToposMorphism g hX hY
  have hpHat : Nonempty ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor)
        (Type (u + 1))).obj (yoneda.obj V) ⟶
      φ.geometric.L.obj ((presheafToSheaf (etaleTopology X.toSchPseudofunctor)
        (Type (u + 1))).obj (yoneda.obj U))) := by
    letI : HasWeakSheafify (etaleTopology Y.toSchPseudofunctor) (Type (u + 1)) :=
      (instHasSheafifyType (J := etaleTopology Y.toSchPseudofunctor)).isRightAdjoint
    letI : HasColimitsOfSize.{u + 1, u + 1}
        (Sheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))) :=
      Sheaf.instHasColimitsOfSize
    have hSieve : ∀ (c : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (S : Sieve c),
        S ∈ (etaleTopology X.toSchPseudofunctor) c →
        Epi (Limits.Sigma.desc fun (i : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
          {a : d ⟶ c // S.arrows a}) => (sectionPairFunctor g hX hY).map i.2.1) := by
      intro c S hS
      have h1 := sectionPair_coveringSieve_epi g hX hY c S hS
      let reindex := Limits.Sigma.desc (fun i : (S.arrows.uncurry : Type _) =>
        Sigma.ι (fun j : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
          {a : d ⟶ c // S.arrows a} => (sectionPairFunctor g hX hY).obj j.1)
          ⟨i.1.1, ⟨i.1.2, i.2⟩⟩)
      apply epi_of_epi_fac (f := reindex) (h := Limits.Sigma.desc
        (fun i : (S.arrows.uncurry : Type _) => (sectionPairFunctor g hX hY).map i.1.2))
      apply Sigma.hom_ext
      intro i
      simp [reindex]
    letI : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
      etaleSite_hasPullbacks X.toSchPseudofunctor
    letI : PreservesLimitsOfShape WalkingCospan (sectionPairFunctor g hX hY) :=
      sectionPairFunctor_preservesPullbacks g hX hY
    refine ⟨?_⟩
    set_option backward.isDefEq.respectTransparency false in
    exact ((sheafificationAdjunction (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).homEquiv
      (yoneda.obj V) (φ.geometric.L.obj
        ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj U)))).symm
      (yonedaEquiv.symm
        ((inverse_image_sheafified_representable (etaleTopology X.toSchPseudofunctor)
          (etaleTopology Y.toSchPseudofunctor) (sectionPairFunctor g hX hY) hSieve
          U).inv.hom.app (op V) s))
  obtain ⟨pHat⟩ := hpHat
  obtain ⟨rEt, rFl, ψ, square, ⟨hModEt⟩, ⟨hModFl⟩⟩ :=
    chartSliceSquareIsoFromSection U V RX RY φ pHat
  let cX := structureSheafComparison X
  let cY := structureSheafComparison Y
  let cXover : (ringCatSheaf RX).over U ≅ (structureSheaf X.toSchPseudofunctor).over U :=
    ((etaleTopology X.toSchPseudofunctor).overPullback RingCat.{u + 1} U).mapIso cX
  let cYover : (ringCatSheaf RY).over V ≅ (structureSheaf Y.toSchPseudofunctor).over V :=
    ((etaleTopology Y.toSchPseudofunctor).overPullback RingCat.{u + 1} V).mapIso cY
  let GXslice := SheafOfModules.restrictScalars.{u + 1} cXover.hom
  let GYsliceInv := SheafOfModules.restrictScalars.{u + 1} cYover.inv
  let Fb := (GXslice.mapHomologicalComplex (ComplexShape.up ℤ)).obj F
  haveI : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks X.toSchPseudofunctor
  haveI : HasPullbacks (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :=
    etaleSite_hasPullbacks Y.toSchPseudofunctor
  have hFbzero : ∀ n : ℤ, (n < a ∨ b < n) → IsZero (Fb.X n) := by
    intro n hn
    change IsZero (GXslice.obj (F.X n))
    exact GXslice.map_isZero (hFzero n hn)
  have hFbFree : ∀ n : ℤ, a ≤ n → n ≤ b →
      SheafOfModules.isFiniteLocallyFree ((ringCatSheaf RX).over U) (Fb.X n) := by
    intro n ha hb
    change SheafOfModules.isFiniteLocallyFree _ (GXslice.obj (F.X n))
    exact restrictScalarsIso_isFiniteLocallyFree cXover (F.X n) (hFfree n ha hb)
  letI : Abelian (SheafOfModules.{u + 1} (ringCatSheaf (RX.over U))) :=
    inferInstanceAs (Abelian (SheafOfModules.{u + 1} ((ringCatSheaf RX).over U)))
  letI : Abelian (SheafOfModules.{u + 1} (ringCatSheaf (RY.over V))) :=
    inferInstanceAs (Abelian (SheafOfModules.{u + 1} ((ringCatSheaf RY).over V)))
  letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (RX.over U))) := by
    letI := derivedSheafLocallySmall (ringCatSheaf (RX.over U))
    exact MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (RY.over V))) := by
    letI := derivedSheafLocallySmall (ringCatSheaf (RY.over V))
    exact MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  letI : (CategoryTheory.Sheaf.modulePullback (RX.over U) (RY.over V) ψ).Additive :=
    (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso
      (RX.over U) (RY.over V) ψ).choose
  let Gring := ((CategoryTheory.Sheaf.modulePullback (RX.over U) (RY.over V) ψ).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj Fb
  let G := (GYsliceInv.mapHomologicalComplex (ComplexShape.up ℤ)).obj Gring
  change ∃ (G' : CochainComplex
        (SheafOfModules.{u + 1} ((structureSheaf Y.toSchPseudofunctor).over V)) ℤ),
      (∀ n : ℤ, (n < a ∨ b < n) → IsZero (G'.X n)) ∧
      (∀ n : ℤ, a ≤ n → n ≤ b →
        SheafOfModules.isFiniteLocallyFree
          ((structureSheaf Y.toSchPseudofunctor).over V) (G'.X n)) ∧
      Nonempty ((Localization.lift
        (((SheafOfModules.overFunctor.{u + 1} (structureSheaf Y.toSchPseudofunctor) V).mapHomologicalComplex
          (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q)
        (sliceRestriction_inverts_quasiIso Y.toSchPseudofunctor V) DerivedCategory.Q).obj E ≅
          DerivedCategory.Q.obj G')
  refine ⟨G, ?_, ?_, ?_⟩
  · intro n hn
    haveI : (CategoryTheory.Sheaf.modulePullback (RX.over U) (RY.over V) ψ).PreservesZeroMorphisms :=
      CategoryTheory.Functor.preservesZeroMorphisms_of_additive _
    change IsZero (GYsliceInv.obj
      ((CategoryTheory.Sheaf.modulePullback (RX.over U) (RY.over V) ψ).obj
        (GXslice.obj (F.X n))))
    exact GYsliceInv.map_isZero
      ((CategoryTheory.Sheaf.modulePullback (RX.over U) (RY.over V) ψ).map_isZero
        (GXslice.map_isZero (hFzero n hn)))
  · intro n ha hb
    have hFb : SheafOfModules.isFiniteLocallyFree ((ringCatSheaf RX).over U) (Fb.X n) :=
      hFbFree n ha hb
    have hGring : SheafOfModules.isFiniteLocallyFree ((ringCatSheaf RY).over V)
        (Gring.X n) := by
      have hFb' : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (RX.over U))
          (Fb.X n) := hFb
      let hFbX : SheafOfModules.{u + 1} (ringCatSheaf (RX.over U)) := Fb.X n
      obtain ⟨q, hq, hq'⟩ :=
        (SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType
          hFbX).mp hFb'
      let _ := hq
      let _ := hq'
      have hLocFree : SheafOfModules.isLocallyFree (ringCatSheaf (RY.over V))
          (Gring.X n) := by
        change SheafOfModules.isLocallyFree _
          ((CategoryTheory.Sheaf.modulePullback (RX.over U) (RY.over V) ψ).obj (Fb.X n))
        exact isLocallyFree_modulePullback (RX.over U) (RY.over V) ψ (Fb.X n) q
      have hFinPres : SheafOfModules.isFinitePresentation (ringCatSheaf (RY.over V))
          (Gring.X n) := by
        have hFP : SheafOfModules.isFinitePresentation ((ringCatSheaf RX).over U)
            (Fb.X n) := hFb.2
        let α := (sheafCompose ((etaleTopology Y.toSchPseudofunctor).over V)
            (forget₂ CommRingCat RingCat.{u + 1})).map ψ.structureMap ≫
          (Functor.sheafPushforwardContinuousId RingCat.{u + 1}
            ((etaleTopology Y.toSchPseudofunctor).over V)).inv.app
            (ringCatSheaf (RY.over V))
        letI : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) α.hom).IsRightAdjoint :=
          Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
            (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _) α.hom)
        letI : (SheafOfModules.pushforward α).IsRightAdjoint :=
          (SheafOfModules.PullbackConstruction.adjunction.{u + 1}
            (F := 𝟭 _) (J := _) (K := _) α).isRightAdjoint
        change SheafOfModules.isFinitePresentation _
          ((CategoryTheory.Sheaf.moduleInverseImage ψ.geometric (RX.over U) ⋙
            SheafOfModules.pullback (F := 𝟭 _) (J := _) (K := _) α).obj (Fb.X n))
        exact CategoryTheory.Sheaf.scalarExtension_isFinitePresentation α _
          (CategoryTheory.Sheaf.moduleInverseImage_isFinitePresentation ψ.geometric
            (RX.over U) (Fb.X n) hFP)
      exact (ObjectProperty.prop_inf_iff
            (SheafOfModules.isLocallyFree (ringCatSheaf (RY.over V)))
            (SheafOfModules.isFinitePresentation (ringCatSheaf (RY.over V)))
            (Gring.X n)).mpr ⟨hLocFree, hFinPres⟩
    change SheafOfModules.isFiniteLocallyFree _ (GYsliceInv.obj (Gring.X n))
    exact restrictScalarsIso_isFiniteLocallyFree cYover.symm (Gring.X n) hGring
  · exact etaleChartModelFinal g hX hY P U a b F hFzero hFfree hFmodel V rEt rFl ψ square
      hModEt hModFl Fb rfl hFbzero hFbFree

/-- A fixed chart and section-pair step: a bounded finite locally free model of a complex on
the source chart yields such a model for its derived pullback on a target chart that locally
factors through it. -/
@[blueprint "etale_perfect_pullback_chart_model"]
theorem etalePerfectPullbackChartModel
    {X Y : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (P : DerivedCategory (SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)))
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (hU : IsAffineEtaleObject U)
    (a b : ℤ)
    (F : CochainComplex
      (SheafOfModules.{u + 1} ((structureSheaf X.toSchPseudofunctor).over U)) ℤ)
    (hFzero : ∀ n : ℤ, (n < a ∨ b < n) → IsZero (F.X n))
    (hFfree : ∀ n : ℤ, a ≤ n → n ≤ b →
      SheafOfModules.isFiniteLocallyFree ((structureSheaf X.toSchPseudofunctor).over U) (F.X n))
    (hFmodel : Nonempty ((Localization.lift
      (((SheafOfModules.overFunctor.{u + 1} (structureSheaf X.toSchPseudofunctor) U).mapHomologicalComplex
        (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q)
      (sliceRestriction_inverts_quasiIso X.toSchPseudofunctor U) DerivedCategory.Q).obj P ≅
        DerivedCategory.Q.obj F))
    (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (hV : IsAffineEtaleObject V)
    (s : (sectionPairPresheaf g U hX hY).obj (op V)) :
    let RX := structureSheafCommRing X.toSchPseudofunctor
    let AX := SheafOfModules.{u + 1} (ringCatSheaf RX)
    letI := derivedSheafLocallySmall (ringCatSheaf RX)
    letI : HasDerivedCategory.{u + 1} AX :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso AX (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard AX))
    let RY := structureSheafCommRing Y.toSchPseudofunctor
    let AY := SheafOfModules.{u + 1} (ringCatSheaf RY)
    letI := derivedSheafLocallySmall (ringCatSheaf RY)
    letI : HasDerivedCategory.{u + 1} AY :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso AY (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard AY))
    let eX := etaleDerivedModuleEquivalence X hX
    let eY := etaleDerivedModuleEquivalence Y hY
    let E := eY.inverse.obj ((dmStackDerivedPullback g hX hY).obj (eX.functor.obj P))
    ∃ (a' b' : ℤ)
      (G : CochainComplex
        (SheafOfModules.{u + 1} ((structureSheaf Y.toSchPseudofunctor).over V)) ℤ),
      (∀ n : ℤ, (n < a' ∨ b' < n) → IsZero (G.X n)) ∧
      (∀ n : ℤ, a' ≤ n → n ≤ b' →
        SheafOfModules.isFiniteLocallyFree
          ((structureSheaf Y.toSchPseudofunctor).over V) (G.X n)) ∧
      Nonempty ((Localization.lift
        (((SheafOfModules.overFunctor.{u + 1} (structureSheaf Y.toSchPseudofunctor) V).mapHomologicalComplex
          (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q)
        (sliceRestriction_inverts_quasiIso Y.toSchPseudofunctor V) DerivedCategory.Q).obj E ≅
          DerivedCategory.Q.obj G) := by
  obtain ⟨G, hGzero, hGfree, hGmodel⟩ :=
    etalePerfectPullbackChartModelFixed g hX hY P U hU a b F hFzero hFfree hFmodel V hV s
  exact ⟨a, b, G, hGzero, hGfree, hGmodel⟩

end HodgeAtoms.Stack
