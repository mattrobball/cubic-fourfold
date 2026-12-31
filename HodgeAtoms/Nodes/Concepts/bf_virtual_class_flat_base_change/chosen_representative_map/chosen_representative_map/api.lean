module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chosen_representative_map.chosen_representative_map
import all HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chosen_representative_map.chosen_representative_map

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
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
/-- The representative map is chosen exactly when the specified preimage isomorphism induces it through a derived Picard assignment. -/
theorem isChosenRepresentativeMap_iff (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) (L : DerivedCategory (SheafOfModules.{1} (ringCatSheaf Rₑ)))
    (Krep : CochainComplex (SheafOfModules.{1} (ringCatSheaf R𝒻)) ℤ)
    (representativeMap : picardStackOfComplex J𝒻 (((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj Krep) ⟶ Pic(hX, L)) :
    IsChosenRepresentativeMap F hF hStk site hX L Krep representativeMap ↔
  let J := J𝒻
  let Fl := SheafOfModules.{1} (ringCatSheaf R𝒻)
  let KL := (DmStackDualComplex F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
    (HodgeAtoms.derivedSheafMonoidalClosedData R𝒻)).obj (op L)
  let forgetAb := SheafOfModules.toSheaf (ringCatSheaf R𝒻)
  let abDerived := forgetAb.mapDerivedCategory.obj KL
  let Qab := DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{1})
  let T : CochainComplex (Sheaf J AddCommGrpCat.{1}) ℤ ⥤ Arrow (Sheaf J AddCommGrpCat.{1}) :=
    transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{1}) inferInstance
  ∃ (eK : (DerivedCategory.Q (C := Fl)).obj Krep ≅ KL)
    (H : CochainComplex (Sheaf J AddCommGrpCat.{1}) ℤ → PicardStackDiagram (AsSmall.{1} (Pseudofunctor.CoGrothendieck F))ᵒᵖ)
    (h : ∀ K, (H K).Transition)
    (maps : PicardStackDiagram.LocalizedMaps H h Qab.obj) (chain : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L)),
    let additiveK := (forgetAb.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep
    let representativeIso : Qab.obj additiveK ≅ Qab.obj (Qab.objPreimage abDerived) :=
      (forgetAb.mapDerivedCategoryFactors.symm.app Krep) ≪≫
        forgetAb.mapDerivedCategory.mapIso eK ≪≫
        (Qab.objObjPreimageIso abDerived).symm
    (∃ hRep : Krep = (DerivedCategory.Q (C := Fl)).objPreimage KL,
      eK = eqToIso (congrArg (DerivedCategory.Q (C := Fl)).obj hRep) ≪≫
        (DerivedCategory.Q (C := Fl)).objObjPreimageIso KL) ∧
    IsDerivedPicardAssignment J T Qab H h (@maps) (@chain) ∧
    HEq representativeMap (maps representativeIso.hom).toStrongTrans := by
  rfl

end HodgeAtoms.Stack
