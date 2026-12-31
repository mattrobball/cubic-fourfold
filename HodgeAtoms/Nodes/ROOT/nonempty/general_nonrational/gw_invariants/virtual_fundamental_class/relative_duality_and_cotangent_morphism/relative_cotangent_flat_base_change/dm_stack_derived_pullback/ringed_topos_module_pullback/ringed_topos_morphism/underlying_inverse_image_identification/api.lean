module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_inverse_image_identification
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_inverse_image_identification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.sheaf_comm_ring_object_comparison.api
public section
open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open CategoryTheory.Sheaf
universe w
namespace CategoryTheory.Sheaf.RingedToposMorphism
variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- The canonical inverse-image identification is the identity on underlying sheaves. -/
theorem underlyingInverseImageIdentification_hom_app_id (g : GeometricMorphism J K)
    (A : Sheaf J CommRingCat.{w}) :
    letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory := BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory := BraidedCategory.ofCartesianMonoidalCategory
    (underlyingInverseImageIdentification g).hom.app A =
      𝟙 (g.L.obj (((sheafCommRingEquivCommRingObj J).functor ⋙
        CommRingObjCat.forget (Sheaf J (Type w))).obj A)) := by
  rw [underlyingInverseImageIdentification.eq_def]
  dsimp only [id, Trans.trans]
  simp only [Iso.symm_hom, Iso.symm_inv, Iso.trans_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_inv_app, Functor.associator_hom_app,
    Functor.leftUnitor_inv_app, Functor.leftUnitor_hom_app, Category.id_comp,
    Category.comp_id, Functor.map_id,
    CommRingObjCat.forget_map, sheafCommRingEquivCommRingObj_counit_hom_underlying,
    sheafCommRingEquivCommRingObj_counit_inv_underlying]
  simp only [Functor.comp_obj, CommRingObjCat.forget_obj, CommRingObjCat.id_hom]
  erw [Category.comp_id, Category.comp_id, Category.comp_id]
  apply eq_of_heq
  rw [eqToIso.hom, eqToHom_app]
  exact eqToHom_heq_id_dom (C := Sheaf K (Type w)) _ _ _

end CategoryTheory.Sheaf.RingedToposMorphism
