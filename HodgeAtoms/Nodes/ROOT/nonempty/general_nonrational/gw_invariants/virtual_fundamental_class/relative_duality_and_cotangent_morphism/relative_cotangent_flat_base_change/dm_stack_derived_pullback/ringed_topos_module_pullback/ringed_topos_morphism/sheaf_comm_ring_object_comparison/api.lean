module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.sheaf_comm_ring_object_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.sheaf_comm_ring_object_comparison
public section
open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
universe u w
namespace CategoryTheory.Sheaf
variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
/-- The counit of the ring-object equivalence is the identity after forgetting to sheaves of sets. -/
theorem sheafCommRingEquivCommRingObj_counit_hom_underlying :
    letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
        BraidedCategory.ofCartesianMonoidalCategory
    ∀ (R : CommRingObjCat (Sheaf J (Type w))),
      (((sheafCommRingEquivCommRingObj J).counitIso.hom.app R).hom) = 𝟙 R.X := by
  intro R
  rfl
/-- The inverse counit of the ring-object equivalence is the identity after forgetting. -/
theorem sheafCommRingEquivCommRingObj_counit_inv_underlying :
    letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
        BraidedCategory.ofCartesianMonoidalCategory
    ∀ (R : CommRingObjCat (Sheaf J (Type w))),
      (((sheafCommRingEquivCommRingObj J).counitIso.inv.app R).hom) = 𝟙 R.X := by
  intro R
  rfl
/-- The functor applied to its inverse keeps the underlying sheaf of sets. -/
theorem sheafCommRingEquivCommRingObj_functor_inverse_underlying :
    letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
        BraidedCategory.ofCartesianMonoidalCategory
    ∀ (R : CommRingObjCat (Sheaf J (Type w))),
      ((sheafCommRingEquivCommRingObj J).functor.obj
        ((sheafCommRingEquivCommRingObj J).inverse.obj R)).X = R.X := by
  intro R
  rfl
/-- The unit of the ring-object equivalence is the identity on underlying sheaves. -/
theorem sheafCommRingEquivCommRingObj_unit_hom_underlying :
    letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
        BraidedCategory.ofCartesianMonoidalCategory
    ∀ (R : Sheaf J CommRingCat.{w}),
      (sheafCompose J (forget CommRingCat.{w})).map
        ((sheafCommRingEquivCommRingObj J).unitIso.hom.app R) = 𝟙 _ := by
  intro R
  rfl
end CategoryTheory.Sheaf
