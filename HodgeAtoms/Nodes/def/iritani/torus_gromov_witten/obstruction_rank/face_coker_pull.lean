module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.face_map_pullback_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.face_cartesian_closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.degree_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.simplicial_module_face_map
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_coker_whisker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion.slice_top_cohomology_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback
import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public noncomputable section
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

/-- The chosen face transformation on pullback modules is conjugate
to the level pullback by the pointwise restriction comparison. -/
theorem simplicialFace_pullback_eq
    {U U' : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (p : U' ⟶ U)
    {k n : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ n) :
    let L := modulePullback (SimplicialSpaceEtaleSite.structureSheaf U)
      (SimplicialSpaceEtaleSite.structureSheaf U') (Ringed p)
    let R := modulePullback (Ring (U.obj k)) (Ring (U'.obj k))
      (EtMap (U'.obj k) (U.obj k) (p.app k))
    let τ := (faceMap_isIso_iff_simplicialFaceCartesian (D := U) φ).choose
    let σ := (faceMap_isIso_iff_simplicialFaceCartesian (D := U') φ).choose
    let H := modulePullback (Ring (U'.obj n)) (Ring (U'.obj k))
      (EtMap (U'.obj k) (U'.obj n) (U'.map φ))
    let G := modulePullback (Ring (U.obj n)) (Ring (U.obj k))
      (EtMap (U.obj k) (U.obj n) (U.map φ))
    ∃ i : L ⋙ degreeModuleRestriction U' n ⋙ H ≅
        (degreeModuleRestriction U n ⋙ G) ⋙ R,
      Functor.whiskerLeft L σ = i.hom ≫ Functor.whiskerRight τ R ≫
        (exists_degreePullbackIso_pointValue p k).choose.hom := by
  intro pstar R τU τU' H G
  have hτUmate := (faceMap_isIso_iff_simplicialFaceCartesian (D := U) φ).choose_spec.1
  have hτU'mate := (faceMap_isIso_iff_simplicialFaceCartesian (D := U') φ).choose_spec.1
  obtain ⟨θn, θk, ι, hθk, hiffBU, hiffBU', hEq⟩ := faceMap_pullback_eq_with_degree p φ τU
    (faceMapPointValueCondition_intro φ (fun M W Uc F hF q hq x => by
      have hmate := hτUmate M W Uc F hF q hq x
      rw [modulePullbackPointValue_app]
      have happ := congrArg
        (fun z => (((eqToIso (degreeModuleRestriction_eq U k)).app M).inv.val.app
          (op Uc)).hom z) hmate
      have hcancel : ∀ z : ((degreeModuleRestriction U k).obj M).val.obj (op Uc),
          (((eqToIso (degreeModuleRestriction_eq U k)).app M).inv.val.app
            (op Uc)).hom
            ((((eqToIso (degreeModuleRestriction_eq U k)).app M).hom.val.app
              (op Uc)).hom z) = z := fun z => by
        have h := congrArg (fun a => (a.val.app (op Uc)).hom z)
          ((eqToIso (degreeModuleRestriction_eq U k)).app M).hom_inv_id
        simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
          ModuleCat.comp_apply] at h
        exact h
      exact (hcancel _).symm.trans happ))
    (Functor.whiskerLeft pstar τU')
    (faceMapPointValueConditionPullback_intro p φ (fun M W Uc F hF q hq x => by
      have hmate := hτU'mate (pstar.obj M) W Uc F hF q hq x
      show ((τU'.app (pstar.obj M)).val.app (op Uc)).hom _ = _
      rw [modulePullbackPointValue_app]
      have happ := congrArg
        (fun z => (((eqToIso (degreeModuleRestriction_eq U' k)).app
          (pstar.obj M)).inv.val.app (op Uc)).hom z) hmate
      have hcancel : ∀ z : ((degreeModuleRestriction U' k).obj
            (pstar.obj M)).val.obj (op Uc),
          (((eqToIso (degreeModuleRestriction_eq U' k)).app
            (pstar.obj M)).inv.val.app (op Uc)).hom
            ((((eqToIso (degreeModuleRestriction_eq U' k)).app
              (pstar.obj M)).hom.val.app (op Uc)).hom z) = z := fun z => by
        have h := congrArg (fun a => (a.val.app (op Uc)).hom z)
          ((eqToIso (degreeModuleRestriction_eq U' k)).app (pstar.obj M)).hom_inv_id
        simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
          ModuleCat.comp_apply] at h
        exact h
      exact (hcancel _).symm.trans happ))
  subst θk
  refine ⟨(Functor.isoWhiskerRight θn.symm H) ≪≫ Functor.isoWhiskerLeft (degreeModuleRestriction U n) ι, ?_⟩
  rw [hEq, Iso.trans_hom, Category.assoc]
  rfl

/-- The quotient of a pulled-back face comparison is the pulled-back
quotient. The projection is identified by the pointwise degree comparison. -/
theorem simplicialFace_cokernel_pullback
    {U U' : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (p : U' ⟶ U)
    {k n : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ n) :
    let L := modulePullback (SimplicialSpaceEtaleSite.structureSheaf U)
      (SimplicialSpaceEtaleSite.structureSheaf U') (Ringed p)
    let R := modulePullback (Ring (U.obj k)) (Ring (U'.obj k))
      (EtMap (U'.obj k) (U.obj k) (p.app k))
    let τ := (faceMap_isIso_iff_simplicialFaceCartesian (D := U) φ).choose
    let σ := (faceMap_isIso_iff_simplicialFaceCartesian (D := U') φ).choose
    ∃ e : L ⋙ cokernel σ ≅ cokernel τ ⋙ R,
      Functor.whiskerLeft L (cokernel.π σ) ≫ e.hom =
        (exists_degreePullbackIso_pointValue p k).choose.inv ≫
          Functor.whiskerRight (cokernel.π τ) R := by
  intro pstar R τU τU'
  let g := EtMap (U'.obj k) (U.obj k) (p.app k)
  have hR : PreservesFiniteColimits R := modulePullback_preservesFiniteColimits
    (Ring (U.obj k)) (Ring (U'.obj k)) g
  let instU := smallEtaleHasDerivedCategory (ofAlgSpace (U.obj k))
  let instU' := smallEtaleHasDerivedCategory (ofAlgSpace (U'.obj k))
  have hRadd : R.Additive := (modulePullback_preserves_kflat_and_quasi_iso
    (Ring (U.obj k)) (Ring (U'.obj k)) g).choose
  exact cokernel_iso_of_whisker τU τU' pstar R (simplicialFace_pullback_eq p φ).choose
    (exists_degreePullbackIso_pointValue p k).choose (simplicialFace_pullback_eq p φ).choose_spec

end HodgeAtoms.Stack
