module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.face_cartesian_closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.simplicial_module_face_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.face_ring_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.sectionPairRingEvaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentChartRestrictionIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareGenerators
import StacksFrontier.AlgebraicGeometry.Simplicial.ComponentRingedTopos.QuasicoherentCartesian
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.FlatBaseChangeExtensions
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.FlatBaseChangeSheafProperty
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_slice_derivations
import StacksFrontier.CategoryTheory.Sites.Localization.SlicePostContinuous
import StacksFrontier.CategoryTheory.Sites.SlicePost.IntoSlice

public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.differential_degree_derivation
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_mate
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_transport

import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_lift

public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_pull_factor
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_differential

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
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




/-- Smoothness relative to the face square suffices for injectivity of
the canonical comparison on differentials. -/
theorem simplicialFace_mono_pullback_of_factor
    {D E : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (l : D ⟶ E)
    {k n : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ n)
    (hp : smoothSpaceHom (l.app k)) {T : AlgSpace.{u}} (b : T ⟶ D.obj k)
    {P : AlgSpace.{u}} (r : D.obj k ⟶ P) (j : P ⟶ D.obj n) (s : P ⟶ E.obj k)
    (hj : r ≫ j = D.map φ) (hs : r ≫ s = l.app k) (hr : smoothSpaceHom r)
    (hc : @IsTwoCartesian (ofAlgSpace P) (ofAlgSpace (D.obj n)) (ofAlgSpace (E.obj k)) (ofAlgSpace (E.obj n))
        (SpaceMap j) (SpaceMap s) (SpaceMap (l.app n)) (SpaceMap (E.map φ))) :
    let τ := (faceMap_isIso_iff_simplicialFaceCartesian (D := D) φ).choose
    Mono ((modulePullback (Ring (D.obj k)) (Ring T) (EtMap T (D.obj k) b)).map
      (τ.app (sheafDifferentialPair (Ringed l).structureMap).1)) := by
  obtain ⟨i, hi⟩ := simplicialFace_differentialOnSections l φ
  have h := pullback_mono_of_smooth_cartesian_factor (l.app n) (l.app k) (E.map φ) (D.map φ)
    (l.naturality φ) r j s hj hs hr hc hp b hi
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, mono_comp_iff_of_isIso, mono_comp_iff_of_isIso] at h
  exact mono_of_mono _ ((modulePullback (Ring (D.obj k)) (Ring T) (EtMap T (D.obj k) b)).map
    (degreeRestriction_sheafDifferentialPair_iso_derivation l k).choose.hom)

end HodgeAtoms.Stack
