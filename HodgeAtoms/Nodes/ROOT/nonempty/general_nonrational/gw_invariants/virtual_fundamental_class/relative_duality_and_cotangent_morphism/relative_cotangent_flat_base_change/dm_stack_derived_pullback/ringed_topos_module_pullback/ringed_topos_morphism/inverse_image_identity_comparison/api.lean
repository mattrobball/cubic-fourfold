module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_identity_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_identity_comparison

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
universe w

namespace CategoryTheory.Sheaf.RingedToposMorphism

open CategoryTheory.Sheaf
attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory
variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {B : Type w} [Category.{w} B]

/-- The identity comparison inverseImageIdentityComparison J, for E := sheafCommRingEquivCommRingObj J
and P := finiteProductCommRingObjectTransport, is the composite in order of: first, with the
associators, the whiskered changeBraiding comparison from E.functor ⋙ Fchosen ⋙ E.inverse to
E.functor ⋙ Fstandard ⋙ E.inverse, where Fchosen is transport along the identity functor on
Sheaf J (Type w) for the chosen finite-product braided structure
Functor.Braided.ofChosenFiniteProducts and Fstandard is transport along the same identity functor
for the standard identity braided structure Functor.Braided.instId, and changeBraiding is the
first component of P.2.2.2.1 at these braided structures at Iso.refl of the identity functor;
second, with the associators, the whiskered transport identity comparison
h := P.2.1 (Sheaf J (Type w)) to E.functor ⋙ E.inverse; third, E.unitIso.symm, the inverse of
the unit of sheafCommRingEquivCommRingObj J, from E.functor ⋙ E.inverse to the identity functor
on Sheaf J CommRingCat. -/
@[blueprint "CategoryTheory.Sheaf.RingedToposMorphism.inverseImageIdentityComparison_def"]
theorem inverseImageIdentityComparison_def (J : GrothendieckTopology C) :
    inverseImageIdentityComparison J =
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
      (calc
        E.functor ⋙ Fchosen ⋙ E.inverse ≅ E.functor ⋙ Fstandard ⋙ E.inverse :=
          (Functor.associator E.functor Fchosen E.inverse) ≪≫
          Functor.isoWhiskerLeft E.functor
            (Functor.isoWhiskerRight changeBraiding E.inverse) ≪≫
          (Functor.associator E.functor Fstandard E.inverse).symm
        _ ≅ E.functor ⋙ E.inverse :=
          Functor.isoWhiskerLeft E.functor (Functor.isoWhiskerRight h E.inverse) ≪≫
            Functor.associator E.functor (𝟭 _) E.inverse
        _ ≅ 𝟭 (Sheaf J CommRingCat.{w}) := E.unitIso.symm) := by
  rfl

end CategoryTheory.Sheaf.RingedToposMorphism

end
