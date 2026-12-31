module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_source.cotangentComplexSiteTransportIso
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

public noncomputable section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- Exact pushforward along a site functor sends the cotangent complex to the cotangent
complex of the transported ring map. -/
@[blueprint "cotangent_cochain_complex_of_sheaf_map_pushforward_derived_iso"]
theorem cotangentCochainComplexOfSheafMap_pushforwardDerivedIso
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (F : D ⥤ C) [F.IsContinuous K J] [F.IsCocontinuous K J]
    {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}
    (φ : A ⟶ B) (φ' : A' ⟶ B')
    (α : (F.sheafPushforwardContinuous CommRingCat.{w} K J).obj A ≅ A')
    (β : (F.sheafPushforwardContinuous CommRingCat.{w} K J).obj B ≅ B')
    (comm : (F.sheafPushforwardContinuous CommRingCat.{w} K J).map φ ≫ β.hom = α.hom ≫ φ')
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))]
    [Limits.PreservesFiniteLimits
      (SheafOfModules.pushforward (F := F)
        (show ringCatSheaf B' ⟶
            (F.sheafPushforwardContinuous RingCat.{w} K J).obj (ringCatSheaf B) from
          (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map β.inv))]
    [Limits.PreservesFiniteColimits
      (SheafOfModules.pushforward (F := F)
        (show ringCatSheaf B' ⟶
            (F.sheafPushforwardContinuous RingCat.{w} K J).obj (ringCatSheaf B) from
          (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map β.inv))] :
    Nonempty ((SheafOfModules.pushforward (F := F)
        (show ringCatSheaf B' ⟶
            (F.sheafPushforwardContinuous RingCat.{w} K J).obj (ringCatSheaf B) from
          (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map β.inv)).mapDerivedCategory.obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)) ≅
      DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ')) := by
  letI : IsIso α.hom := ⟨α.inv, α.hom_inv_id, α.inv_hom_id⟩
  letI : IsIso β.hom := ⟨β.inv, β.hom_inv_id, β.inv_hom_id⟩
  let P := SheafOfModules.pushforward (F := F)
    (show ringCatSheaf B' ⟶
        (F.sheafPushforwardContinuous RingCat.{w} K J).obj (ringCatSheaf B) from
      (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map β.inv)
  haveI : P.Additive := inferInstance
  have hβinv : CategoryTheory.inv β.hom = β.inv := by
    apply CategoryTheory.IsIso.inv_eq_of_hom_inv_id
    exact β.hom_inv_id
  obtain ⟨hC⟩ := cotangentCochainComplexOfSheafMap_siteTransportIso F φ φ' α.hom β.hom comm
  rw [hβinv] at hC
  exact ⟨(Functor.mapDerivedCategoryFactors P).app (cotangentCochainComplexOfSheafMap φ) ≪≫
    DerivedCategory.Q.mapIso hC⟩

end HodgeAtoms.Stack