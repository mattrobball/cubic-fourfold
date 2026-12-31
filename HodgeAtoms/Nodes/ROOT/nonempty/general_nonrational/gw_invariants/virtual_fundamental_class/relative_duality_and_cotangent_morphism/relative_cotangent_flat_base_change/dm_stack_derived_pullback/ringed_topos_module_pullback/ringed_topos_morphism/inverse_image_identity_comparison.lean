module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_ring_sheaves
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.geometric_morphism_data_public.id

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
universe w

section

namespace CategoryTheory.Sheaf.RingedToposMorphism

open CategoryTheory.Sheaf
attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory
variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {B : Type w} [Category.{w} B]

/-- The identity comparison is obtained from the identity comparison for transported
commutative ring objects and the unit of the existing sheaf/ring-object equivalence. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_identity_comparison"]
noncomputable def inverseImageIdentityComparison (J : GrothendieckTopology C) :
    ringedInverseImage (GeometricMorphism.id J) ≅
      𝟭 (Sheaf J CommRingCat.{w}) := by
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let E := sheafCommRingEquivCommRingObj J
  let P := finiteProductCommRingObjectTransport
  letI : PreservesFiniteLimits (𝟭 (Sheaf J (Type w))) := inferInstance
  let chosenBraided : (𝟭 (Sheaf J (Type w))).Braided :=
    Functor.Braided.ofChosenFiniteProducts (𝟭 (Sheaf J (Type w)))
  let standardBraided : (𝟭 (Sheaf J (Type w))).Braided := Functor.Braided.instId
  letI : (𝟭 (Sheaf J (Type w))).Braided := chosenBraided
  let Fchosen := (P.1 (Sheaf J (Type w)) (Sheaf J (Type w))
    (𝟭 (Sheaf J (Type w)))).1
  let Fstandard := @P.1 (Sheaf J (Type w)) (Sheaf J (Type w))
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (𝟭 (Sheaf J (Type w))) standardBraided |>.1
  let changeBraiding :=
    (@P.2.2.2.1 (Sheaf J (Type w)) (Sheaf J (Type w))
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      (𝟭 (Sheaf J (Type w))) (𝟭 (Sheaf J (Type w)))
      chosenBraided standardBraided (Iso.refl (𝟭 (Sheaf J (Type w))))).1
  let h := P.2.1 (Sheaf J (Type w))
  change E.functor ⋙
    Fchosen ⋙
    E.inverse ≅ 𝟭 (Sheaf J CommRingCat.{w})
  calc
    E.functor ⋙
        Fchosen ⋙ E.inverse ≅ E.functor ⋙ Fstandard ⋙ E.inverse :=
      (Functor.associator E.functor Fchosen E.inverse) ≪≫
      Functor.isoWhiskerLeft E.functor
        (Functor.isoWhiskerRight changeBraiding E.inverse) ≪≫
      (Functor.associator E.functor Fstandard E.inverse).symm
    _ ≅ E.functor ⋙ E.inverse :=
      Functor.isoWhiskerLeft E.functor (Functor.isoWhiskerRight h E.inverse) ≪≫
        Functor.associator E.functor (𝟭 _) E.inverse
    _ ≅ 𝟭 (Sheaf J CommRingCat.{w}) := E.unitIso.symm

end CategoryTheory.Sheaf.RingedToposMorphism

end

end
