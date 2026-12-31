module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.geometric_morphism_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.finite_product_comm_ring_object_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.sheaf_comm_ring_object_comparison

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
universe w

@[expose] section

namespace CategoryTheory.Sheaf

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory
variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- Inverse image on sheaves of commutative rings, obtained by transporting the
commutative ring object structure along the inverse image of a geometric morphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_ring_sheaves"]
noncomputable def ringedInverseImage (f : GeometricMorphism J K) :
    Sheaf J CommRingCat.{w} ⥤ Sheaf K CommRingCat.{w} := by
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  letI : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
  let E₁ := sheafCommRingEquivCommRingObj J
  let E₂ := sheafCommRingEquivCommRingObj K
  let T := (finiteProductCommRingObjectTransport.1
    (Sheaf J (Type w)) (Sheaf K (Type w)) f.L).1
  exact E₁.functor ⋙ T ⋙ E₂.inverse

end CategoryTheory.Sheaf

end

end
