module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.sheaf_comm_ring_object_comparison.api

public noncomputable section
namespace CategoryTheory.Sheaf.RingedToposMorphism
open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf CartesianMonoidalCategory
attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory
universe w

/-- Forgetting rings identifies the unit with the set-valued unit. -/
theorem ringedInverseDirectAdjunction_unit_forget
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f : GeometricMorphism J K) (A : Sheaf J CommRingCat.{w}) :
    (sheafCompose J (forget CommRingCat.{w})).map
      ((ringedInverseDirectAdjunction f).unit.app A) =
    f.adj.unit.app ((sheafCompose J (forget CommRingCat.{w})).obj A) := by
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  letI : PreservesLimitsOfSize.{0, 0} f.R := f.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts f.R := inferInstance
  letI : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
  letI : f.R.Braided := Functor.Braided.ofChosenFiniteProducts f.R
  let E₁ := sheafCommRingEquivCommRingObj J
  let E₂ := sheafCommRingEquivCommRingObj K
  let T := finiteProductCommRingObjectTransport.1
  let a := (finiteProductCommRingObjectTransport.2.2.2.2
    (Sheaf J (Type w)) (Sheaf K (Type w)) f.L f.R f.adj).1
  let q := sheafCompose J (forget CommRingCat.{w})
  let t₁ := E₁.toAdjunction.unit.app A
  let t₂ := E₁.inverse.map (a.unit.app (E₁.functor.obj A))
  let t₃ := ((T _ _ f.R).1 ⋙ E₁.inverse).map
    (E₂.symm.toAdjunction.unit.app (((E₁.functor ⋙ (T _ _ f.L).1).obj A)))
  have h₁ : q.map t₁ = 𝟙 _ :=
    sheafCommRingEquivCommRingObj_unit_hom_underlying J A
  have h₂ : q.map t₂ = f.adj.unit.app (q.obj A) := by
    exact eq_of_heq ((finiteProductCommRingObjectTransport.2.2.2.2
      (Sheaf J (Type w)) (Sheaf K (Type w)) f.L f.R f.adj).2.2.2.1
      (E₁.functor.obj A))
  have h₃ : q.map t₃ = 𝟙 _ := by
    have h := sheafCommRingEquivCommRingObj_counit_inv_underlying K
      ((T _ _ f.L).1.obj (E₁.functor.obj A))
    change f.R.map (E₂.counitIso.inv.app ((T _ _ f.L).1.obj (E₁.functor.obj A))).hom = 𝟙 _
    rw [h]
    exact f.R.map_id _
  change q.map (t₁ ≫ t₂ ≫ t₃) = _
  rw [Functor.map_comp, Functor.map_comp, h₁, h₂, h₃]
  set_option backward.isDefEq.respectTransparency false in
    rw [Category.id_comp]
  change f.adj.unit.app (q.obj A) ≫ 𝟙 ((f.L ⋙ f.R).obj (q.obj A)) = _
  exact Category.comp_id _

/-- Forgetting rings commutes with the inverse/direct-image adjunction transpose. -/
theorem ringedInverseDirectAdjunction_homEquiv_forget
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f : GeometricMorphism J K) (A : Sheaf J CommRingCat.{w})
    (B : Sheaf K CommRingCat.{w}) (t : (ringedInverseImage f).obj A ⟶ B) :
    (sheafCompose J (forget CommRingCat.{w})).map
      ((ringedInverseDirectAdjunction f).homEquiv A B t) =
    f.adj.homEquiv ((sheafCompose J (forget CommRingCat.{w})).obj A)
      ((sheafCompose K (forget CommRingCat.{w})).obj B)
      ((sheafCompose K (forget CommRingCat.{w})).map t) := by
  rw [Adjunction.homEquiv_apply, Functor.map_comp,
    ringedInverseDirectAdjunction_unit_forget]
  change f.adj.unit.app _ ≫ f.R.map ((sheafCompose K (forget CommRingCat.{w})).map t) = _
  exact (Adjunction.homEquiv_apply f.adj _ _ _).symm

end CategoryTheory.Sheaf.RingedToposMorphism
