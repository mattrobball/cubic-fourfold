module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.face_map_pullback_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.face_cartesian_closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.degree_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.simplicial_module_face_map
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

/-- A levelwise pullback preserving the mono face map gives a mono face upstairs. -/
theorem simplicialFace_mono_pullback
    {U U' : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (p : U' ⟶ U)
    {k n : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ n)
    (M : SheafOfModules.{u+1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U)))
    (hm : Mono ((modulePullback (Ring (U.obj k)) (Ring (U'.obj k))
      (EtMap (U'.obj k) (U.obj k) (p.app k))).map
      ((faceMap_isIso_iff_simplicialFaceCartesian (D := U) φ).choose.app M))) :
    Mono ((faceMap_isIso_iff_simplicialFaceCartesian (D := U') φ).choose.app
      ((modulePullback (SimplicialSpaceEtaleSite.structureSheaf U)
        (SimplicialSpaceEtaleSite.structureSheaf U') (Ringed p)).obj M)) := by
  let pstar := modulePullback (SimplicialSpaceEtaleSite.structureSheaf U)
    (SimplicialSpaceEtaleSite.structureSheaf U') (Ringed p)
  let τU := (faceMap_isIso_iff_simplicialFaceCartesian (D := U) φ).choose
  let τU' := (faceMap_isIso_iff_simplicialFaceCartesian (D := U') φ).choose
  have hτUmate := (faceMap_isIso_iff_simplicialFaceCartesian (D := U) φ).choose_spec.1
  have hτU'mate := (faceMap_isIso_iff_simplicialFaceCartesian (D := U') φ).choose_spec.1
  obtain ⟨θn, θk, ι, hiffBU, hiffBU', hEq⟩ := faceMap_pullback_eq p φ τU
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
  change Mono ((Functor.whiskerLeft pstar τU').app M)
  rw [hEq]
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  infer_instance

end HodgeAtoms.Stack
