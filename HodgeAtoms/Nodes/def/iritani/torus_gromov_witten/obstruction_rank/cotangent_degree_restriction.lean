module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.obstruction_rank.two_term.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_quasicoherent_counit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.simplicial_derived_pullback_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_total_qc_weak_serre
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.mappingCocone_single_zero_map_terms
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.mappingCocone_single_zero_map_support
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothAtlasSplitPair.api
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothRelativeCotangentOnCech.api
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm.simplicial_smooth_cotangent
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm.levelwise_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_source.cotangentComplexPushforwardDerivedIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.etale_cotangent_complex_is_qc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeRestrictionStructureMapCompat
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.child2.homology_commute
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.represented_smooth_cech_module_pullback_exact
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardExactCocontinuous

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u w

local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)
local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory

/-- Degree restriction of each cohomology sheaf of the total-site cotangent
complex of a map of semisimplicial algebraic spaces is quasi-coherent. -/
theorem simplicialCotangent_degreeRestriction_isQuasicoherent
    {D E : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (d : D ⟶ E)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))]
    (i : ℤ) (n : SemiSimplexCategoryᵒᵖ) :
    let N : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)) :=
      (HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj
        (ringedToposCotangentComplex.{u + 1} (Ringed d))
    SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor))
      ((SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj N) := by
  intro N
  rw [SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D n]
  let F := SimplicialSpaceEtaleSite.degreeInclusion D n
  let J := SimplicialSpaceEtaleSite.topology D
  let Ktop := etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor
  have hcont : F.IsContinuous Ktop J :=
    ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1
      (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf D n H)⟩
  have hcocont : F.IsCocontinuous Ktop J :=
    degreeInclusion_isCocontinuous D n
  let Sdeg : Sheaf Ktop CommRingCat.{u + 1} :=
    structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor
  let Rtot : Sheaf J CommRingCat.{u + 1} :=
    SimplicialSpaceEtaleSite.structureSheaf D
  let Sp : Sheaf Ktop CommRingCat.{u + 1} :=
    (F.sheafPushforwardContinuous CommRingCat.{u + 1} Ktop J).obj Rtot
  let φk : ringCatSheaf Sdeg ⟶
      (F.sheafPushforwardContinuous RingCat.{u + 1} Ktop J).obj (ringCatSheaf Rtot) :=
    (sheafCompose Ktop (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
      (⟨(simplicialDegreeStructureSheafIso (X := D) n).hom⟩ : Sdeg ⟶ Sp)
  let restr : SheafOfModules.{u + 1} (ringCatSheaf Rtot) ⥤
      SheafOfModules.{u + 1} (ringCatSheaf Sdeg) :=
    SheafOfModules.pushforward φk
  let Rlvl := ringCatSheaf Sdeg
  let := derivedSheafLocallySmall Rlvl
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} Rlvl) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} Rlvl) (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{u + 1} Rlvl)))
  let βiso : Sp ≅ Sdeg :=
    { hom := ⟨(simplicialDegreeStructureSheafIso (X := D) n).inv⟩
      inv := ⟨(simplicialDegreeStructureSheafIso (X := D) n).hom⟩
      hom_inv_id := by
        apply Sheaf.hom_ext
        exact (simplicialDegreeStructureSheafIso (X := D) n).inv_hom_id
      inv_hom_id := by
        apply Sheaf.hom_ext
        exact (simplicialDegreeStructureSheafIso (X := D) n).hom_inv_id }
  let Ra := Ringed d
  let Rn := inducedEtaleRingedToposMorphism (SpaceMap (d.app n))
    (algebraicSpace_isDeligneMumford (E.obj n))
    (algebraicSpace_isDeligneMumford (D.obj n))
  have hcompat := degreeRestriction_structureMap_compat d n
  dsimp only at hcompat
  obtain ⟨αiso, hcomm⟩ := hcompat
  have hexact : CategoryTheory.exactFunctor
      (SheafOfModules.{u + 1} (ringCatSheaf Rtot))
      (SheafOfModules.{u + 1} (ringCatSheaf Sdeg)) restr :=
    Stacks.SheafOfModules.exactFunctor_pushforward_of_isCocontinuous.{u + 1, u + 1, u + 1, u + 1,
      u + 1, u + 1} F φk
  have : CategoryTheory.Limits.PreservesFiniteColimits restr :=
    CategoryTheory.exactFunctor.preservesFiniteColimits hexact
  have : CategoryTheory.Limits.PreservesFiniteLimits restr :=
    CategoryTheory.exactFunctor.preservesFiniteLimits hexact
  have : restr.PreservesZeroMorphisms :=
    CategoryTheory.Functor.preservesZeroMorphisms_of_preserves_terminal_object
  have : restr.Additive :=
    CategoryTheory.Functor.additive_of_preserves_binary_products restr
  obtain ⟨hDer⟩ : Nonempty (restr.mapDerivedCategory.obj (ringedToposCotangentComplex.{u + 1} Ra) ≅
      ringedToposCotangentComplex.{u + 1} Rn) :=
    cotangentCochainComplexOfSheafMap_pushforwardDerivedIso (B := Rtot) (B' := Sdeg)
      F Ra.structureMap Rn.structureMap αiso βiso hcomm
  obtain ⟨eH, _⟩ := homology_mapDerivedCategory restr i
  let e := (eH.app _).symm.trans ((HomologicalComplexUpToQuasiIso.homologyFunctor _
    (ComplexShape.up ℤ) i).mapIso hDer)
  have hqcLevel := etaleCotangentComplexIsQC
    (algebraicSpace_isDeligneMumford (D.obj n))
    (algebraicSpace_isDeligneMumford (E.obj n)) (SpaceMap (d.app n)) i
  exact (SheafOfModules.isQuasicoherent Rlvl).prop_of_iso e.symm hqcLevel

/-- Each degree restriction of the relative differential sheaf of a map of
semisimplicial algebraic spaces is quasi-coherent. -/
theorem sheafDifferentialPair_degreeRestriction_isQuasicoherent
    {D E : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (d : D ⟶ E)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))]
    (n : SemiSimplexCategoryᵒᵖ) :
    SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor))
      ((SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj
        (sheafDifferentialPair (Ringed d).structureMap).1) := by
  let φ := Ringed d
  have hIso0 : (DerivedCategory.homologyFunctor _ 0).obj
      (ringedToposCotangentComplex.{u + 1} φ) ≅
      (sheafDifferentialPair φ.structureMap).1 :=
    (@asIso _ _ _ _ _
      (cotangentDegreeZeroAugmentation_existsUnique φ.structureMap).choose_spec.2.1) ≪≫
      (DerivedCategory.homologyFunctor _ 0).mapIso
        ((DerivedCategory.singleFunctorIsoCompQ _ 0).app _).symm ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _
  let N : SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)) :=
    (HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) 0).obj
      (ringedToposCotangentComplex.{u + 1} φ)
  have hN : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor))
      ((SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj N) :=
    simplicialCotangent_degreeRestriction_isQuasicoherent d 0 n
  exact (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing
        (ofAlgSpace (D.obj n)).toSchPseudofunctor))).prop_of_iso
    ((SimplicialSpaceEtaleSite.degreeModuleRestriction D n).mapIso hIso0) hN

end HodgeAtoms.Stack
