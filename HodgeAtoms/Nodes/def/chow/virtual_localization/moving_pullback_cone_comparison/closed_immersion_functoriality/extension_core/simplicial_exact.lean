module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.cech_mono
public import HodgeAtoms.Nodes.Concepts.simplicial_lisse_module_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.represented_smooth_cech_module_pullback_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_diagram_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion.slice_top_cohomology_pullback
import TauCeti.CategoryTheory.Abelian.Exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialDegreeRingedRestriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_etale_augmentation_square_chart_compat.simplicialDegreeProjectionCell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public section
namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open SimplicialSpaceEtaleSite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Level" X:arg => StackInGroupoids.toSchPseudofunctor (ofAlgSpace X)
local notation "Chart" X:arg => AlgebraicSpaceEtaleObject (Level X)
local notation "Ring" X:arg => structureSheafCommRing (Level X)
local notation "Incl" D:arg n:arg => SimplicialSpaceEtaleSite.degreeInclusion D n
local notation "SpaceMap" f:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom f : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)
local notation "EtMap" X:arg Y:arg f:arg =>
  inducedEtaleRingedToposMorphism (SpaceMap f)
    (algebraicSpace_isDeligneMumford Y) (algebraicSpace_isDeligneMumford X)
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

/-- A degreewise smooth map of semisimplicial spaces gives exact pullback
on modules over the total small étale sites. -/
theorem coneSpecialization_simplicialExact
    {D E : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{0}} (p : D ⟶ E)
    (hp : ∀ n, smoothSpaceHom (p.app n)) :
    PreservesFiniteLimits (modulePullback.{1} _ _ (Ringed p)) ∧
      PreservesFiniteColimits (modulePullback.{1} _ _ (Ringed p)) := by
  let L := modulePullback.{1} _ _ (Ringed p)
  have hc : PreservesFiniteColimits L := by
    let adj : L.IsLeftAdjoint := (modulePullbackDirectImageAdjunction _ _ (Ringed p)).isLeftAdjoint
    infer_instance
  refine ⟨?_, hc⟩
  suffices L.PreservesMonomorphisms from Functor.preservesFiniteLimits_of_preservesMonomorphisms L
  constructor
  intro M N f hf
  apply coneSpecialization_cechMono
  intro n
  let a := simplicialDegreeRingedRestriction E n
  let b := simplicialDegreeRingedRestriction D n
  let q := EtMap (D.obj n) (E.obj n) (p.app n)
  obtain ⟨eq⟩ := simplicialDegreeProjectionCell p n b a
    (simplicialDegreeRingedRestriction_isRestriction D n)
    (simplicialDegreeRingedRestriction_isRestriction E n)
  obtain ⟨e⟩ := simplicialDegreeRingedRestriction_module E n
  obtain ⟨d⟩ := simplicialDegreeRingedRestriction_module D n
  let i : L ⋙ degreeModuleRestriction D n ≅ degreeModuleRestriction E n ⋙ modulePullback.{1} _ _ q :=
    Functor.isoWhiskerLeft L d.symm ≪≫ (modulePullbackCompIso (Ringed p) b).symm ≪≫
    modulePullbackTwoIso.{1} eq ≪≫ modulePullbackCompIso a q ≪≫ Functor.isoWhiskerRight e (modulePullback.{1} _ _ q)
  have hq : PreservesFiniteLimits (modulePullback.{1} _ _ q) :=
    (algebraicSpace_modulePullback_exact_of_flat (p.app n)
      (isRepresentableWith_flat_of_smooth (hp n))).1
  have he : PreservesFiniteLimits (degreeModuleRestriction E n) :=
    (degreeModuleRestriction_exactFunctor E n).preservesFiniteLimits
  have h : PreservesFiniteLimits (L ⋙ degreeModuleRestriction D n) :=
    preservesFiniteLimits_of_natIso i.symm
  exact (L ⋙ degreeModuleRestriction D n).map_mono f
end HodgeAtoms.Stack
