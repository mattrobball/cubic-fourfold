module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation
public import HodgeAtoms.Nodes.Concepts.lisse_etale_relative_cotangent_public.representedSmoothCech
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentChartRestrictionIso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_homology_cartesian_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_homology_cartesian_face
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_locally_small

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Bicategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "DiagramX" X:max hX:max a:max =>
  representedSmoothCech X (IsDeligneMumford.isAlgebraicStack hX) a

local notation "DiagramS" S:max hS:max a:max =>
  representedSmoothCech S hS a

local notation "CechSheaf" X:max hX:max a:max =>
  SimplicialSpaceEtaleSite.structureSheaf (DiagramX X hX a)

local notation "CechRing" X:max hX:max a:max =>
  ringCatSheaf (CechSheaf X hX a)

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

/-- The total-site cotangent homology is cartesian along face maps in the
Stacks sense: for every face map `φ` from degree `n` to degree `m`, the
pullback of the degree-`m` component of `H_i(K)` along the level map of `φ`
is isomorphic to its degree-`n` component. The components are the degree
restrictions of `H_i(K)` along the degree inclusions, with modules
transported along `simplicialDegreeStructureSheafIso`. -/
@[blueprint "relative_dm_cotangent_total_homology_cartesian"]
theorem relativeDmCotangentTotal_homology_isCartesian
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (A : RelativeDmCotangentPresentation f) (hX : IsDeligneMumford X)
    (hS : IsAlgebraicStack S)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (CechRing X hX A.source))]
    (i : ℤ) :
    let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
    let d := relativeCechSquareSourceMap hS hX.isAlgebraicStack
      (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f cellF
      A.base A.source A.chartMap A.chartComm
    let N := (HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj
      (ringedToposCotangentComplex.{u + 1} (Ringed d))
    let Fcomp : ∀ k : SemiSimplexCategoryᵒᵖ,
        SheafOfModules.{u + 1} (ringCatSheaf
          (structureSheafCommRing
            (ofAlgSpace ((DiagramX X hX A.source).obj k)).toSchPseudofunctor)) :=
      fun k =>
        letI : (SimplicialSpaceEtaleSite.degreeInclusion (DiagramX X hX A.source) k).IsContinuous
            (etaleTopology (ofAlgSpace ((DiagramX X hX A.source).obj k)).toSchPseudofunctor)
            (SimplicialSpaceEtaleSite.topology (DiagramX X hX A.source)) :=
          ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1
            (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf _ k H)⟩
        let Sdeg : Sheaf (etaleTopology (ofAlgSpace ((DiagramX X hX A.source).obj k)).toSchPseudofunctor)
            CommRingCat.{u + 1} :=
          structureSheafCommRing (ofAlgSpace ((DiagramX X hX A.source).obj k)).toSchPseudofunctor
        let Rtot : Sheaf (SimplicialSpaceEtaleSite.topology (DiagramX X hX A.source))
            CommRingCat.{u + 1} :=
          SimplicialSpaceEtaleSite.structureSheaf (DiagramX X hX A.source)
        let Sp : Sheaf (etaleTopology (ofAlgSpace ((DiagramX X hX A.source).obj k)).toSchPseudofunctor)
            CommRingCat.{u + 1} :=
          ((SimplicialSpaceEtaleSite.degreeInclusion (DiagramX X hX A.source) k).sheafPushforwardContinuous
            CommRingCat.{u + 1}
            (etaleTopology (ofAlgSpace ((DiagramX X hX A.source).obj k)).toSchPseudofunctor)
            (SimplicialSpaceEtaleSite.topology (DiagramX X hX A.source))).obj Rtot
        let φk : ringCatSheaf Sdeg ⟶
            ((SimplicialSpaceEtaleSite.degreeInclusion (DiagramX X hX A.source) k).sheafPushforwardContinuous
              RingCat.{u + 1}
              (etaleTopology (ofAlgSpace ((DiagramX X hX A.source).obj k)).toSchPseudofunctor)
              (SimplicialSpaceEtaleSite.topology (DiagramX X hX A.source))).obj (ringCatSheaf Rtot) :=
          (sheafCompose (etaleTopology (ofAlgSpace ((DiagramX X hX A.source).obj k)).toSchPseudofunctor)
            (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
            (⟨(simplicialDegreeStructureSheafIso k).hom⟩ : Sdeg ⟶ Sp)
        (SheafOfModules.pushforward φk).obj N
    ∀ ⦃m n : SemiSimplexCategoryᵒᵖ⦄ (_φ : n ⟶ m),
      Nonempty ((modulePullback
          (structureSheafCommRing (ofAlgSpace ((DiagramX X hX A.source).obj m)).toSchPseudofunctor)
          (structureSheafCommRing (ofAlgSpace ((DiagramX X hX A.source).obj n)).toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism (SpaceMap ((DiagramX X hX A.source).map _φ))
            (algebraicSpace_isDeligneMumford ((DiagramX X hX A.source).obj m))
            (algebraicSpace_isDeligneMumford ((DiagramX X hX A.source).obj n)))).obj
        (Fcomp m) ≅ Fcomp n) := by
  intro cellF d N Fcomp m n φ
  let D := DiagramX X hX A.source
  let E := DiagramS S hS A.base
  letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf
      (structureSheafCommRing (ofAlgSpace (D.obj m)).toSchPseudofunctor))) := by
    letI := derivedSheafLocallySmall (ringCatSheaf
      (structureSheafCommRing (ofAlgSpace (D.obj m)).toSchPseudofunctor))
    exact MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf
      (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor))) := by
    letI := derivedSheafLocallySmall (ringCatSheaf
      (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor))
    exact MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  have hA_m := relativeDmCotangentTotal_homology_degree A hX hS i m
  have hA_n := relativeDmCotangentTotal_homology_degree A hX hS i n
  have hB := relativeDmCotangentTotal_homology_face A hX hS φ
  dsimp only at hA_m hA_n hB
  obtain ⟨eA_m⟩ := hA_m
  obtain ⟨eA_n⟩ := hA_n
  obtain ⟨⟨hLim, hColim⟩, hBC⟩ := hB
  let dm : (ofAlgSpace (D.obj m)).toSchPseudofunctor ⟶
      (ofAlgSpace (E.obj m)).toSchPseudofunctor := SpaceMap (d.app m)
  let dn : (ofAlgSpace (D.obj n)).toSchPseudofunctor ⟶
      (ofAlgSpace (E.obj n)).toSchPseudofunctor := SpaceMap (d.app n)
  let pm : (ofAlgSpace (D.obj n)).toSchPseudofunctor ⟶
      (ofAlgSpace (D.obj m)).toSchPseudofunctor := SpaceMap (D.map φ)
  let qm : (ofAlgSpace (E.obj n)).toSchPseudofunctor ⟶
      (ofAlgSpace (E.obj m)).toSchPseudofunctor := SpaceMap (E.map φ)
  let rdm : Sheaf.RingedToposMorphism
      (structureSheafCommRing (ofAlgSpace (E.obj m)).toSchPseudofunctor)
      (structureSheafCommRing (ofAlgSpace (D.obj m)).toSchPseudofunctor) :=
    inducedEtaleRingedToposMorphism dm
      (algebraicSpace_isDeligneMumford _) (algebraicSpace_isDeligneMumford _)
  let rdn : Sheaf.RingedToposMorphism
      (structureSheafCommRing (ofAlgSpace (E.obj n)).toSchPseudofunctor)
      (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor) :=
    inducedEtaleRingedToposMorphism dn
      (algebraicSpace_isDeligneMumford _) (algebraicSpace_isDeligneMumford _)
  let rpm : Sheaf.RingedToposMorphism
      (structureSheafCommRing (ofAlgSpace (D.obj m)).toSchPseudofunctor)
      (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor) :=
    inducedEtaleRingedToposMorphism pm
      (algebraicSpace_isDeligneMumford _) (algebraicSpace_isDeligneMumford _)
  let rqm : Sheaf.RingedToposMorphism
      (structureSheafCommRing (ofAlgSpace (E.obj m)).toSchPseudofunctor)
      (structureSheafCommRing (ofAlgSpace (E.obj n)).toSchPseudofunctor) :=
    inducedEtaleRingedToposMorphism qm
      (algebraicSpace_isDeligneMumford _) (algebraicSpace_isDeligneMumford _)
  have hwn : D.map φ ≫ d.app m = d.app n ≫ E.map φ := d.naturality φ
  let f₁ : (ofAlgSpace (D.obj n)).toSchPseudofunctor ⟶
      (ofAlgSpace (E.obj m)).toSchPseudofunctor := pm.vcomp dm
  let f₂ : (ofAlgSpace (D.obj n)).toSchPseudofunctor ⟶
      (ofAlgSpace (E.obj m)).toSchPseudofunctor := dn.vcomp qm
  let en : f₁ ≅ f₂ :=
    (CategoryTheory.Pseudofunctor.ofPresheafMapComp (D.map φ).hom (d.app m).hom).symm ≪≫
      eqToIso (congrArg (fun k => SpaceMap k) hwn) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp (d.app n).hom (E.map φ).hom
  let θ := etaleRingedToposTwoCellIso
    (algebraicSpace_isDeligneMumford (E.obj m))
    (algebraicSpace_isDeligneMumford (D.obj n)) en
  let s₁ := etaleRingedToposCompositionIso dm pm
    (algebraicSpace_isDeligneMumford (E.obj m))
    (algebraicSpace_isDeligneMumford (D.obj m))
    (algebraicSpace_isDeligneMumford (D.obj n))
  let s₂ := etaleRingedToposCompositionIso qm dn
    (algebraicSpace_isDeligneMumford (E.obj m))
    (algebraicSpace_isDeligneMumford (E.obj n))
    (algebraicSpace_isDeligneMumford (D.obj n))
  let δ : Sheaf.RingedToposMorphism.Iso (rdm.comp rpm) (rqm.comp rdn) :=
    (ringedToposIsoSymm s₁).trans (θ.trans s₂)
  haveI hBCi : IsIso (ringedToposCotangentBaseChange.{u + 1} rdm rdn rqm rpm δ) := hBC δ
  let eBC : (ringedToposTotalLeftPullback _ _ rpm).obj
      (ringedToposCotangentComplex.{u + 1} rdm) ≅
      ringedToposCotangentComplex.{u + 1} rdn :=
    asIso (ringedToposCotangentBaseChange.{u + 1} rdm rdn rqm rpm δ)
  have hstruct := ringedToposTotalLeftPullback_structures
    (structureSheafCommRing (ofAlgSpace (D.obj m)).toSchPseudofunctor)
    (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor) rpm
  dsimp only at hstruct
  letI := hLim
  letI := hColim
  obtain ⟨-, -, hhom⟩ := hstruct
  obtain ⟨hIso, hhom⟩ := hhom
  obtain ⟨eHom, -⟩ := hhom
    (cotangentCochainComplexOfSheafMap.{u + 1} rdm.structureMap) i
  let eFac := (DerivedCategory.homologyFunctorFactors
    (SheafOfModules.{u + 1} (ringCatSheaf
      (structureSheafCommRing (ofAlgSpace (D.obj m)).toSchPseudofunctor))) i).app
    (cotangentCochainComplexOfSheafMap.{u + 1} rdm.structureMap)
  have eHom2 :
      (HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj
          ((ringedToposTotalLeftPullback _ _ rpm).obj
            (ringedToposCotangentComplex.{u + 1} rdm)) ≅
        (modulePullback _ _ rpm).obj
          ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj
            (ringedToposCotangentComplex.{u + 1} rdm)) :=
    eHom.trans ((modulePullback _ _ rpm).mapIso eFac.symm)
  have eMid :
      (modulePullback _ _ rpm).obj
          ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj
            (ringedToposCotangentComplex.{u + 1} rdm)) ≅
        (HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj
          (ringedToposCotangentComplex.{u + 1} rdn) :=
    eHom2.symm.trans ((HomologicalComplexUpToQuasiIso.homologyFunctor _
      (ComplexShape.up ℤ) i).mapIso eBC)
  refine ⟨?_⟩
  exact ((modulePullback _ _ rpm).mapIso eA_m).trans (eMid.trans eA_n.symm)

end HodgeAtoms.Stack
