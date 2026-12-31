module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_chart_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_space_module_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_chart_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_space_module_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

set_option autoImplicit false

universe u

/-- Pullback of a module section at the identity chart along a morphism `q : A ⟶ B`
of algebraic spaces, defined via the unit of `modulePullbackDirectImageAdjunction`
evaluated at the tautological section pair over `q`. -/
@[blueprint "chart_section_pullback"]
noncomputable def chartSectionPullback {A B : Spaces.AlgSpace.{u}} (q : A ⟶ B)
    {M : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (ofAlgSpace B).toSchPseudofunctor))}
    (x : chartSections M) :
    chartSections ((spaceModulePullback q).obj M) :=
  let φ : StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace B) :=
    Pseudofunctor.ofPresheafMap q.hom
  let hB := algebraicSpace_isDeligneMumford B
  let hA := algebraicSpace_isDeligneMumford A
  let s : (sectionPairPresheaf (X := ofAlgSpace B) (X' := ofAlgSpace A)
      φ (identityChart B) hB hA).obj (op (identityChart A)) :=
    spSectionPairAt q (identityChart A) (identityChart B)
      (identityChart_eq A) (identityChart_eq B)
  let uM := (Sheaf.modulePullbackDirectImageAdjunction.{u + 1}
    (structureSheafCommRing (ofAlgSpace B).toSchPseudofunctor)
    (structureSheafCommRing (ofAlgSpace A).toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism φ hB hA)).unit.app M
  let raw : ↥(((Sheaf.modulePullback.{u + 1}
      (structureSheafCommRing (ofAlgSpace B).toSchPseudofunctor)
      (structureSheafCommRing (ofAlgSpace A).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism φ hB hA)).obj M).val.obj (op (identityChart A))) :=
    (uM.val.app (op (identityChart B)) x :
      (sectionPairFunctor φ hB hA).obj (identityChart B) ⟶
        (SheafOfModules.toSheaf
          (ringCatSheaf (structureSheafCommRing (ofAlgSpace A).toSchPseudofunctor)) ⋙
          sheafCompose (etaleTopology (ofAlgSpace A).toSchPseudofunctor)
            (forget AddCommGrpCat.{u + 1})).obj
          ((Sheaf.modulePullback.{u + 1}
            (structureSheafCommRing (ofAlgSpace B).toSchPseudofunctor)
            (structureSheafCommRing (ofAlgSpace A).toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism φ hB hA)).obj M)).hom.app
      (op (identityChart A)) s
  let hEq : (spaceModulePullback q).obj M =
      (Sheaf.modulePullback.{u + 1}
        (structureSheafCommRing (ofAlgSpace B).toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace A).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism φ hB hA)).obj M :=
    Functor.congr_obj (spaceModulePullback_eq q) M
  ((eqToIso hEq).inv).val.app (op (identityChart A)) raw

end HodgeAtoms.Stack
