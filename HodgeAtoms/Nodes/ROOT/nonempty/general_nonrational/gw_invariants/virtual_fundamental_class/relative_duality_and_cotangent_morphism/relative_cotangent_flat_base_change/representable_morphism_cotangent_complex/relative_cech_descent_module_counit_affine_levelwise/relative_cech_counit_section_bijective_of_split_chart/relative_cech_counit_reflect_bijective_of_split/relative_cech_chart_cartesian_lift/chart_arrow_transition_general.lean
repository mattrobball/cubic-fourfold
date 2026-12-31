module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_chart_module_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_space_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_chart_module_restriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_space_module_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_restrict_chart_functor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.face_cartesian_closure

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The chart transition for one arrow of the total site of an arbitrary
semisimplicial algebraic space: natural on all modules, and invertible on
modules cartesian along the face of the arrow. -/
@[blueprint "cech_chart_arrow_transition_general"]
theorem cechChartArrowTransition_general
    {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    {E U : SimplicialSpaceEtaleSite D} (r : E ⟶ U) :
    ∃ t : SimplicialSpaceEtaleSite.chartModuleRestriction U ⋙
        spaceModulePullback r.hom.left ⟶ SimplicialSpaceEtaleSite.chartModuleRestriction E,
      ∀ K : SheafOfModules.{u + 1}
          (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)),
        simplicialFaceCartesian r.hom.right K → IsIso (t.app K) := by
  obtain ⟨τ, _, hτ⟩ := faceMap_isIso_iff_simplicialFaceCartesian (D := D) r.hom.right
  have chartIso : ∀ W : SimplicialSpaceEtaleSite D,
      SimplicialSpaceEtaleSite.chartModuleRestriction W ≅
        SimplicialSpaceEtaleSite.degreeModuleRestriction D W.obj.right ⋙
          spaceModulePullback W.obj.hom := by
    intro W
    rw [SimplicialSpaceEtaleSite.chartModuleRestriction_eq, restrictChartFunctor_eq,
      spaceModulePullback_eq]
  have hw : r.hom.left ≫ U.obj.hom = E.obj.hom ≫ D.map r.hom.right := r.hom.w
  have hG : spaceModulePullback (D.map r.hom.right) =
      Sheaf.modulePullback.{u + 1}
        (structureSheafCommRing (ofAlgSpace (D.obj U.obj.right)).toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace (D.obj E.obj.right)).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism
          (HodgeAtoms.Stack.ofPresheafHom
            (InducedCategory.Hom.hom (D.map r.hom.right) :
              AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _))
          (algebraicSpace_isDeligneMumford (D.obj U.obj.right))
          (algebraicSpace_isDeligneMumford (D.obj E.obj.right))) := by
    rw [spaceModulePullback_eq]
  let eU := chartIso U
  let eE := chartIso E
  let mid : (SimplicialSpaceEtaleSite.degreeModuleRestriction D U.obj.right ⋙
        spaceModulePullback U.obj.hom) ⋙ spaceModulePullback r.hom.left ≅
      (SimplicialSpaceEtaleSite.degreeModuleRestriction D U.obj.right ⋙
        Sheaf.modulePullback.{u + 1}
          (structureSheafCommRing (ofAlgSpace (D.obj U.obj.right)).toSchPseudofunctor)
          (structureSheafCommRing (ofAlgSpace (D.obj E.obj.right)).toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism
            (HodgeAtoms.Stack.ofPresheafHom
              (InducedCategory.Hom.hom (D.map r.hom.right) :
                AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _))
            (algebraicSpace_isDeligneMumford (D.obj U.obj.right))
            (algebraicSpace_isDeligneMumford (D.obj E.obj.right)))) ⋙
        spaceModulePullback E.obj.hom :=
    (Functor.associator _ _ _) ≪≫
      Functor.isoWhiskerLeft _ (spaceModulePullbackCompIso r.hom.left U.obj.hom).symm ≪≫
      Functor.isoWhiskerLeft _ (spaceModulePullbackCongr hw) ≪≫
      Functor.isoWhiskerLeft _ (spaceModulePullbackCompIso E.obj.hom (D.map r.hom.right)) ≪≫
      Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (eqToIso hG) _) ≪≫
      (Functor.associator _ _ _).symm
  refine ⟨(Functor.isoWhiskerRight eU _).hom ≫ mid.hom ≫
    Functor.whiskerRight τ _ ≫ (eE.symm).hom, fun K hK => ?_⟩
  haveI : IsIso (τ.app K) := (hτ K).mp hK
  rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app]
  infer_instance

end HodgeAtoms.Stack
