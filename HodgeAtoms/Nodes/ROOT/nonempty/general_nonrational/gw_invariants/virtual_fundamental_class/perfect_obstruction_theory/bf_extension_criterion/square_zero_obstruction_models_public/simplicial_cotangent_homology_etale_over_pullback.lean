module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_pullback_site
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion
public import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.simplicial_cotangent_homology_epi_of_levelwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.simplicial_cotangent_homology_zero_of_levelwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.alg_space_cotangent_homology_etale_over_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicial_cotangent_base_change_of_levelwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.relative_dm_cotangent_flat_level_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap.api

/-!
# Cotangent base change of a simplicial square that is étale over the fibre product in each degree
-/

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite Bicategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option quotPrecheck false in
local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

/-- For a square of semisimplicial algebraic spaces that in each degree is étale over the fibre
product, the total cotangent base-change map is an epimorphism on homology in degrees at least
`-1`. -/
theorem simplicialCotangentBaseChange_homology_epi_of_etale_over_pullback
    {U V U' V' : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (d : U ⟶ V) (d' : U' ⟶ V') (p : U' ⟶ U) (q : V' ⟶ V)
    (hw : p ≫ d = d' ≫ q)
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U')))]
    (δ : Sheaf.RingedToposMorphism.Iso ((Ringed d).comp (Ringed p))
      ((Ringed q).comp (Ringed d')))
    (hδ : δ.toGeometricIso.beta =
      @Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
        (SimplicialSpaceEtaleSite.pullbackFunctorCompIso d p) (Type (u + 1)) _
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d).1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p).1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (p ≫ d)).1 ≪≫
      eqToIso (congrArg (fun m => (Ringed m).geometric.R) hw) ≪≫
      (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
        (SimplicialSpaceEtaleSite.pullbackFunctorCompIso q d') (Type (u + 1)) _
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism q).1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d').1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (d' ≫ q)).1).symm)
    (hlift : ∀ (n : SemiSimplexCategoryᵒᵖ) (hwn : p.app n ≫ d.app n = d'.app n ≫ q.app n),
      IsEtaleSpaceHom (ObjectProperty.homMk
        (pullback.lift (p.app n).hom (d'.app n).hom (congrArg InducedCategory.Hom.hom hwn)) :
        U'.obj n ⟶ (⟨pullback (d.app n).hom (q.app n).hom,
          isAlgebraicSpace_pullback (d.app n).hom (q.app n).hom
            (U.obj n).property (V'.obj n).property (V.obj n).property⟩ : AlgSpace.{u})))
    (i : ℤ) (hi : -2 < i) :
    Epi ((DerivedCategory.homologyFunctor _ i).map
      (ringedToposCotangentBaseChange.{u + 1} (Ringed d) (Ringed d') (Ringed q) (Ringed p) δ)) := by
  refine simplicialCotangentBaseChange_homology_epi_of_levelwise d d' p q hw δ hδ i ?_
  intro n _ _
  dsimp only
  have hwn : p.app n ≫ d.app n = d'.app n ≫ q.app n := congrArg (fun m => m.app n) hw
  let en := CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
    (congrArg (fun k : U'.obj n ⟶ V.obj n => InducedCategory.Hom.hom k) hwn)
  obtain ⟨β, hβ, hθ⟩ := etaleRingedToposTwoCellIso_toGeometricIso
    (algebraicSpace_isDeligneMumford (V.obj n)) (algebraicSpace_isDeligneMumford (U'.obj n)) en
  obtain ⟨δn, hδn⟩ := simplicialSpaceEtaleDegreeRingedSquareIso d d' p q hw n
    (etaleRingedToposTwoCellIso (algebraicSpace_isDeligneMumford (V.obj n))
      (algebraicSpace_isDeligneMumford (U'.obj n)) en)
  have hlev := algSpaceCotangentBaseChange_homology_epi_mono_of_etale_over_pullback
    (d.app n) (d'.app n) (p.app n) (q.app n) hwn (hlift n hwn) δn hδn
  exact ⟨δn, _, β, hβ, congrArg (fun e => e.alpha) hθ, hδn, hlev.1 i hi⟩

/-- For a square of semisimplicial algebraic spaces that in each degree is étale over the fibre
product, the total cotangent base-change map is an isomorphism on homology in degree `0`. -/
theorem simplicialCotangentBaseChange_homology_zero_isIso_of_etale_over_pullback
    {U V U' V' : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (d : U ⟶ V) (d' : U' ⟶ V') (p : U' ⟶ U) (q : V' ⟶ V)
    (hw : p ≫ d = d' ≫ q)
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U')))]
    (δ : Sheaf.RingedToposMorphism.Iso ((Ringed d).comp (Ringed p))
      ((Ringed q).comp (Ringed d')))
    (hδ : δ.toGeometricIso.beta =
      @Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
        (SimplicialSpaceEtaleSite.pullbackFunctorCompIso d p) (Type (u + 1)) _
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d).1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p).1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (p ≫ d)).1 ≪≫
      eqToIso (congrArg (fun m => (Ringed m).geometric.R) hw) ≪≫
      (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
        (SimplicialSpaceEtaleSite.pullbackFunctorCompIso q d') (Type (u + 1)) _
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism q).1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d').1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (d' ≫ q)).1).symm)
    (hlift : ∀ (n : SemiSimplexCategoryᵒᵖ) (hwn : p.app n ≫ d.app n = d'.app n ≫ q.app n),
      IsEtaleSpaceHom (ObjectProperty.homMk
        (pullback.lift (p.app n).hom (d'.app n).hom (congrArg InducedCategory.Hom.hom hwn)) :
        U'.obj n ⟶ (⟨pullback (d.app n).hom (q.app n).hom,
          isAlgebraicSpace_pullback (d.app n).hom (q.app n).hom
            (U.obj n).property (V'.obj n).property (V.obj n).property⟩ : AlgSpace.{u}))) :
    IsIso ((DerivedCategory.homologyFunctor _ 0).map
      (ringedToposCotangentBaseChange.{u + 1} (Ringed d) (Ringed d') (Ringed q) (Ringed p) δ)) := by
  refine simplicialCotangentBaseChange_homology_zero_isIso_of_levelwise d d' p q hw δ hδ ?_
  intro n _ _
  dsimp only
  have hwn : p.app n ≫ d.app n = d'.app n ≫ q.app n := congrArg (fun m => m.app n) hw
  let en := CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
    (congrArg (fun k : U'.obj n ⟶ V.obj n => InducedCategory.Hom.hom k) hwn)
  obtain ⟨β, hβ, hθ⟩ := etaleRingedToposTwoCellIso_toGeometricIso
    (algebraicSpace_isDeligneMumford (V.obj n)) (algebraicSpace_isDeligneMumford (U'.obj n)) en
  obtain ⟨δn, hδn⟩ := simplicialSpaceEtaleDegreeRingedSquareIso d d' p q hw n
    (etaleRingedToposTwoCellIso (algebraicSpace_isDeligneMumford (V.obj n))
      (algebraicSpace_isDeligneMumford (U'.obj n)) en)
  have hlev := algSpaceCotangentBaseChange_homology_epi_mono_of_etale_over_pullback
    (d.app n) (d'.app n) (p.app n) (q.app n) hwn (hlift n hwn) δn hδn
  have h1 := hlev.1 0 (by lia)
  have h2 := hlev.2 0 (by lia)
  exact ⟨δn, _, β, hβ, congrArg (fun e => e.alpha) hθ, hδn, isIso_of_mono_of_epi _⟩

/-- For a square of semisimplicial algebraic spaces that in each degree is étale over the fibre
product, the total cotangent base-change map is an epimorphism on homology in degrees at least `-1`
and a monomorphism on homology in degrees at least `0`. -/
@[blueprint "simplicial_cotangent_homology_etale_over_pullback"]
theorem simplicialCotangentBaseChange_homology_epi_mono_of_etale_over_pullback
    {U V U' V' : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (d : U ⟶ V) (d' : U' ⟶ V') (p : U' ⟶ U) (q : V' ⟶ V)
    (hw : p ≫ d = d' ≫ q)
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U')))]
    (δ : Sheaf.RingedToposMorphism.Iso ((Ringed d).comp (Ringed p))
      ((Ringed q).comp (Ringed d')))
    (hδ : δ.toGeometricIso.beta =
      @Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
        (SimplicialSpaceEtaleSite.pullbackFunctorCompIso d p) (Type (u + 1)) _
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d).1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p).1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (p ≫ d)).1 ≪≫
      eqToIso (congrArg (fun m => (Ringed m).geometric.R) hw) ≪≫
      (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
        (SimplicialSpaceEtaleSite.pullbackFunctorCompIso q d') (Type (u + 1)) _
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism q).1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d').1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (d' ≫ q)).1).symm)
    (hlift : ∀ (n : SemiSimplexCategoryᵒᵖ) (hwn : p.app n ≫ d.app n = d'.app n ≫ q.app n),
      IsEtaleSpaceHom (ObjectProperty.homMk
        (pullback.lift (p.app n).hom (d'.app n).hom (congrArg InducedCategory.Hom.hom hwn)) :
        U'.obj n ⟶ (⟨pullback (d.app n).hom (q.app n).hom,
          isAlgebraicSpace_pullback (d.app n).hom (q.app n).hom
            (U.obj n).property (V'.obj n).property (V.obj n).property⟩ : AlgSpace.{u}))) :
    (∀ i : ℤ, -2 < i → Epi ((DerivedCategory.homologyFunctor _ i).map
      (ringedToposCotangentBaseChange.{u + 1} (Ringed d) (Ringed d') (Ringed q) (Ringed p) δ))) ∧
    (∀ i : ℤ, -2 + 1 < i → Mono ((DerivedCategory.homologyFunctor _ i).map
      (ringedToposCotangentBaseChange.{u + 1} (Ringed d) (Ringed d') (Ringed q) (Ringed p) δ))) := by
  refine ⟨simplicialCotangentBaseChange_homology_epi_of_etale_over_pullback d d' p q hw δ hδ hlift,
    fun i hi => ?_⟩
  rcases (show 0 = i ∨ 0 < i by lia) with rfl | hpos
  · have h0 := simplicialCotangentBaseChange_homology_zero_isIso_of_etale_over_pullback
      d d' p q hw δ hδ hlift
    exact @IsIso.mono_of_iso _ _ _ _ _ h0
  · have hle : ((Sheaf.ringedToposTotalLeftPullback _ _ (Ringed p)).obj
        (ringedToposCotangentComplex.{u + 1} (Ringed d))).IsLE 0 :=
      (Sheaf.ringedToposTotalLeftPullback_structures _ _ (Ringed p)).2.1 0 _
        (ringedToposCotangentComplex_isLE.{u + 1} (Ringed d))
    exact ((DerivedCategory.isLE_iff _ 0).mp hle i hpos).mono _

end HodgeAtoms.Stack
