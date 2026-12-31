module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentChartRestrictionIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.module_pullback_unit_underlying_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.simplicial_slice_counit_component
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import StacksFrontier.CategoryTheory.Sites.Localization.SlicePostContinuous
import StacksFrontier.CategoryTheory.Sites.SlicePost.IntoSlice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.face_map_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.face_ring_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.simplicial_module_face_map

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

set_option backward.isDefEq.respectTransparency false in
/-- A module on the total small étale site of a semisimplicial algebraic space is
cartesian along a face `φ`, in the concrete form used by
`simplicialSlice_counit_component`: the module pullback of its degree-`n`
restriction along the small étale ringed morphism of `D(φ)` is isomorphic to its
degree-`k` restriction, by an isomorphism whose mate on types sends the section
of the module over a degree-`n` chart to its restriction along every total-site
arrow over `φ` represented by a section pair. -/
@[blueprint "qc_face_cartesian.simplicialFaceCartesian"]
def simplicialFaceCartesian {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    {k n : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ n)
    (M : SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))) : Prop :=
  let g := EtMap (D.obj k) (D.obj n) (D.map φ)
  let Mn := (SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj M
  let Mk := (SimplicialSpaceEtaleSite.degreeModuleRestriction D k).obj M
  ∃ e : (modulePullback (Ring (D.obj n)) (Ring (D.obj k)) g).obj Mn ≅ Mk,
    let t := modulePullbackMateOnTypes g Mn Mk e.hom
    let en := (eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D n)).app M
    let ek := (eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D k)).app M
    ∀ (W : Chart (D.obj n)) (U : Chart (D.obj k))
      (f : (Incl D k).obj U ⟶ (Incl D n).obj W) (_ : f.hom.right = φ)
      (q : ((sectionPairFunctor (SpaceMap (D.map φ))
        (algebraicSpace_isDeligneMumford (D.obj n))
        (algebraicSpace_isDeligneMumford (D.obj k))).obj W).obj.obj (op U))
      (_ : f.hom.left = q.1),
    let p := (sectionPairsToEtaleInverseImage
      (algebraicSpace_isDeligneMumford (D.obj n))
      (algebraicSpace_isDeligneMumford (D.obj k)) (SpaceMap (D.map φ)) W).hom.app (op U) q
    ∀ x : M.val.obj (op ((Incl D n).obj W)),
      let F := SheafOfModules.toSheaf (ringCatSheaf (Ring (D.obj k))) ⋙
        sheafCompose (etaleTopology (Level (D.obj k))) (forget AddCommGrpCat.{u + 1})
      ek.hom.val.app (op U) (evaluateDirectImageSection (F := F.obj Mk) g.geometric p
        (t.hom.app (op W) (en.inv.val.app (op W) x))) = M.val.map f.op x

/-- The concrete face-cartesian condition is the defining condition of
`simplicialFaceCartesian`. -/
@[blueprint "qc_face_cartesian.simplicialFaceCartesian_iff"]
theorem simplicialFaceCartesian_iff {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    {k n : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ n)
    (M : SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))) :
    simplicialFaceCartesian φ M ↔
  let g := EtMap (D.obj k) (D.obj n) (D.map φ)
  let Mn := (SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj M
  let Mk := (SimplicialSpaceEtaleSite.degreeModuleRestriction D k).obj M
  ∃ e : (modulePullback (Ring (D.obj n)) (Ring (D.obj k)) g).obj Mn ≅ Mk,
    let t := modulePullbackMateOnTypes g Mn Mk e.hom
    let en := (eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D n)).app M
    let ek := (eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D k)).app M
    ∀ (W : Chart (D.obj n)) (U : Chart (D.obj k))
      (f : (Incl D k).obj U ⟶ (Incl D n).obj W) (_ : f.hom.right = φ)
      (q : ((sectionPairFunctor (SpaceMap (D.map φ))
        (algebraicSpace_isDeligneMumford (D.obj n))
        (algebraicSpace_isDeligneMumford (D.obj k))).obj W).obj.obj (op U))
      (_ : f.hom.left = q.1),
    let p := (sectionPairsToEtaleInverseImage
      (algebraicSpace_isDeligneMumford (D.obj n))
      (algebraicSpace_isDeligneMumford (D.obj k)) (SpaceMap (D.map φ)) W).hom.app (op U) q
    ∀ x : M.val.obj (op ((Incl D n).obj W)),
      let F := SheafOfModules.toSheaf (ringCatSheaf (Ring (D.obj k))) ⋙
        sheafCompose (etaleTopology (Level (D.obj k))) (forget AddCommGrpCat.{u + 1})
      ek.hom.val.app (op U) (evaluateDirectImageSection (F := F.obj Mk) g.geometric p
        (t.hom.app (op W) (en.inv.val.app (op W) x))) = M.val.map f.op x :=
  Iff.rfl

set_option backward.isDefEq.respectTransparency false in
/-- A quasi-coherent module on the total small étale site of a semisimplicial
algebraic space is cartesian along every face: quasi-coherent modules are
cartesian (Stacks Tag 0D7M, the direction from quasi-coherence on the total
site to cartesianness of the transition maps). -/
@[blueprint "qc_face_cartesian"]
theorem qc_face_cartesian {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    {k n : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ n)
    {M : SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))}
    (hM : M.IsQuasicoherent) : simplicialFaceCartesian φ M := by
  obtain ⟨τ, hτ⟩ := simplicialModule_faceMap (D := D) φ (faceCartesianRingCompat (D := D) φ)
  have : IsIso (τ.app M) := qc_faceMap_isIso φ hM (τ.app M) (hτ M)
  rw [simplicialFaceCartesian_iff]
  exact ⟨asIso (τ.app M), fun W U f hf q hq => hτ M W U f hf q hq⟩

end HodgeAtoms.Stack
