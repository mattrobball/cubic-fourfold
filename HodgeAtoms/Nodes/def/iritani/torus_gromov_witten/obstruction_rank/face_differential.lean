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




/-- On relative differentials the face transformation is the map of
differentials of the level square, under restriction to each degree. -/
theorem simplicialFace_differentialOnSections
    {D E : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (l : D ⟶ E)
    {k n : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ n) :
    let M : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)) := (sheafDifferentialPair (Ringed l).structureMap).1
    let τ := Exists.choose (faceMap_isIso_iff_simplicialFaceCartesian (D := D) φ)
    let t : (modulePullback (Ring (D.obj n)) (Ring (D.obj k)) (EtMap (D.obj k) (D.obj n) (D.map φ))).obj ((SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj M) ⟶
        (SimplicialSpaceEtaleSite.degreeModuleRestriction D k).obj M := NatTrans.app τ M
    let z : (SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj M ≅
        (sheafDifferentialPair (EtMap (D.obj n) (E.obj n) (l.app n)).structureMap).1 := (degreeRestriction_sheafDifferentialPair_iso_derivation l n).choose
    let w : (SimplicialSpaceEtaleSite.degreeModuleRestriction D k).obj M ≅
        (sheafDifferentialPair (EtMap (D.obj k) (E.obj k) (l.app k)).structureMap).1 := (degreeRestriction_sheafDifferentialPair_iso_derivation l k).choose
    ∃ i : dmModulePullback (SpaceMap (D.map φ))
      (algebraicSpace_isDeligneMumford (D.obj n)) (algebraicSpace_isDeligneMumford (D.obj k)) ≅ (modulePullback (Ring (D.obj n)) (Ring (D.obj k)) (EtMap (D.obj k) (D.obj n) (D.map φ))),
      DmRelativeDifferentialOnSections (algebraicSpace_isDeligneMumford (E.obj n))
      (algebraicSpace_isDeligneMumford (D.obj n)) (algebraicSpace_isDeligneMumford (E.obj k))
      (algebraicSpace_isDeligneMumford (D.obj k))
      (SpaceMap (l.app n)) (SpaceMap (l.app k)) (SpaceMap (D.map φ))
      (i.hom.app _ ≫ (modulePullback (Ring (D.obj n)) (Ring (D.obj k)) (EtMap (D.obj k) (D.obj n) (D.map φ))).map z.inv ≫ t ≫ w.hom) := by
  intro M τ t z w
  apply dmRelativeDifferential_of_transportedMate
  intro W U p b
  let σ := sectionPairsToEtaleInverseImage (algebraicSpace_isDeligneMumford (D.obj n))
    (algebraicSpace_isDeligneMumford (D.obj k)) (SpaceMap (D.map φ)) W
  have : IsIso σ := relativeCechSquareAugmentation_sectionPairs_isIso _ _ _ _
  have hi : IsIso (σ.hom.app (op U)) := by infer_instance
  obtain ⟨q, rfl⟩ := (ConcreteCategory.bijective_of_isIso (σ.hom.app (op U))).surjective p
  obtain ⟨f, hf, hq⟩ := simplicialFace_section_lift (D := D) φ W U q
  obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    ((simplicialDegreeStructureSheafIso (X := D) n).inv.app (op W))).surjective b
  let en := (eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D n)).app M
  let ek := (eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D k)).app M
  let d := (sheafDifferentialPair (Ringed l).structureMap).2
  have hn := (degreeRestriction_sheafDifferentialPair_iso_derivation l n).choose_spec (op W) x
  have hr := faceCartesianRingCompat (D := D) φ W U f hf q hq x
  have hm := (faceMap_isIso_iff_simplicialFaceCartesian (D := D) φ).choose_spec.1
    M W U f hf q hq (d.d x)
  have hz : z.inv.val.app (op W)
      ((sheafDifferentialPair (EtMap (D.obj n) (E.obj n) (l.app n)).structureMap).2.d
        ((simplicialDegreeStructureSheafIso (X := D) n).inv.app (op W) x)) =
      en.inv.val.app (op W) (d.d x) :=
    (congrArg (fun y => z.inv.val.app (op W) y) hn.symm).trans
      (congrArg (fun h => h.val.app (op W) (en.inv.val.app (op W) (d.d x))) z.hom_inv_id)
  have he := hm.trans (d.d_map f.op x).symm
  have hs := congrArg (fun y => ek.inv.val.app (op U) y) he
  rw [hz, hr]
  have hk := (degreeRestriction_sheafDifferentialPair_iso_derivation l k).choose_spec
    (op U) ((SimplicialSpaceEtaleSite.structureSheaf D).obj.map f.op x)
  refine Eq.trans ?_ hk
  refine congrArg (fun y => w.hom.val.app (op U) y) ?_
  refine Eq.trans ?_ hs
  have hcancel (y : ((SimplicialSpaceEtaleSite.degreeModuleRestriction D k).obj M).val.obj (op U)) :
      y = ek.inv.val.app (op U) (ek.hom.val.app (op U) y) :=
    congrArg (fun h => h.val.app (op U) y) ek.hom_inv_id.symm
  exact hcancel _

end HodgeAtoms.Stack
