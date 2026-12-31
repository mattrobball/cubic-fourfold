module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.representative_value
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chosen_representative_map.chosen_representative_map.api
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.is_picard_stack_of
public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory.Limits AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
  (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
  (hStk : F.IsStack (Scheme.fppfTopology.over S))
  (site : @StackBigFlatSite S F (fun T => hF (op T)))

set_option quotPrecheck false in
local notation "J𝒻(" F ", " site ")" => (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
  (StackBigFlatSite.siteTopology site)
set_option quotPrecheck false in
local notation "R𝒻(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site
set_option quotPrecheck false in
local notation "Xₛ" => (StackOver.ofSlice F hF hStk).X
set_option quotPrecheck false in
local notation "Rₑ" => structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
set_option quotPrecheck false in
local notation "R𝒻" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site
set_option quotPrecheck false in
local notation "J𝒻" => (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
  (StackBigFlatSite.siteTopology site)
variable [GrothendieckTopology.HasSheafCompose J𝒻(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
  [HasSheafify J𝒻(F, site) AddCommGrpCat.{1}] [GrothendieckTopology.WEqualsLocallyBijective J𝒻(F, site) AddCommGrpCat.{1}]
  [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R𝒻(site)))]
  [HasDerivedCategory.{1} (Sheaf J𝒻(F, site) AddCommGrpCat.{1})]

set_option quotPrecheck false in
local notation "Pic(" h ", " E ")" => dmStackDualPicard F hF hStk site h (bigFlatToSmallEtaleRingedTopos F hF hStk site h) E

set_option backward.isDefEq.respectTransparency false in
/-- Evaluate a chosen representative of the dual Picard stack using
the cycle formula in any isomorphic model of the derived dual. -/
theorem markedChosenClass (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) (L : DerivedCategory (SheafOfModules.{1} (ringCatSheaf Rₑ)))
    (Krep : CochainComplex (SheafOfModules.{1} (ringCatSheaf R𝒻)) ℤ)
    (representativeMap : picardStackOfComplex J𝒻 (((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj Krep) ⟶ Pic(hX, L)) :
    IsChosenRepresentativeMap F hF hStk site hX L Krep representativeMap →
  let J := J𝒻
  let Fl := SheafOfModules.{1} (ringCatSheaf R𝒻)
  let KL := (DmStackDualComplex F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
    (HodgeAtoms.derivedSheafMonoidalClosedData R𝒻)).obj (op L)
  let forgetAb := SheafOfModules.toSheaf (ringCatSheaf R𝒻)
  let abDerived := forgetAb.mapDerivedCategory.obj KL
  let K := (forgetAb.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep
  let A := (goodTruncationArrow (Sheaf J AddCommGrpCat.{1})).obj K
  let G := forgetAb.mapDerivedCategory
  let H := DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{1}) 1
  ∀ (P : DerivedCategory Fl) (cmp : KL ≅ P)
    (hP : IsPicardStackOf abDerived Pic(hX, L)) (U : AsSmall.{1} F.CoGrothendieck)
    (x : sliceQuotientObjects J A.left A.right A.hom U)
    (z : (H.obj (G.obj P)).obj.obj (op U)),
    (∀ (γ : cokernel A.hom ⟶ H.obj (G.obj P))
        (h : Krep = (DerivedCategory.Q (C := Fl)).objPreimage KL),
      cokernel.π A.hom ≫ γ =
        derivedCycleClass K (kernel.ι (K.d 1 2)) (kernel.condition _) ≫
          H.map (forgetAb.mapDerivedCategoryFactors.inv.app Krep ≫ G.map
            (eqToIso (congrArg (DerivedCategory.Q (C := Fl)).obj h) ≪≫
              DerivedCategory.Q.objObjPreimageIso KL ≪≫ cmp).hom) →
      quotientObjectValue γ U x = z) →
    (H.map (G.map cmp.hom)).hom.app (op U)
      (picardPointClass abDerived hP ⟨U, (representativeMap.app ⟨op U⟩).toFunctor.obj x⟩) = z := by
  intro hr J Fl KL forgetAb abDerived K A G H P cmp hP U x z hz
  obtain ⟨e, D, ht, maps, chain, ⟨hRep, he⟩, hAssign, hα⟩ :=
    (isChosenRepresentativeMap_iff F hF hStk site hX L Krep representativeMap).mp hr
  subst e
  rw [picardPointClass_eq]
  exact markedRepresentativeValue hAssign G Krep K (forgetAb.mapDerivedCategoryFactors.symm.app Krep)
    hRep cmp ((isPicardStackOf_iff _ _).mp hP) representativeMap hα U x z hz

end HodgeAtoms.Stack
