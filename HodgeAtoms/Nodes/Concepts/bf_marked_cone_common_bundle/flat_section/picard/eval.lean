module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.atlas_class
public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory.MonoidalCategory CategoryTheory.Limits AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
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

/-- Evaluate the class of a Picard point in first homology, then apply
the map on homology induced by the specified arrow out of the dual. -/
noncomputable def markedRoofSectionEval (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (L : DerivedCategory (SheafOfModules.{1} (ringCatSheaf Rₑ))) :
    let Fl := SheafOfModules.{1} (ringCatSheaf R𝒻)
    let KL := (DmStackDualComplex F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
      (HodgeAtoms.derivedSheafMonoidalClosedData R𝒻)).obj (op L)
    let U := SheafOfModules.toSheaf (ringCatSheaf R𝒻)
    let ab := U.mapDerivedCategory.obj KL
    let H := DerivedCategory.homologyFunctor Fl 1
    ∀ (Q : DerivedCategory Fl) (_ : KL ⟶ Q)
      (_ : IsPicardStackOf ab Pic(hX, L)) (z : (Pic(hX, L)).CoGrothendieck),
      (H.obj Q).val.obj (op z.base) := by
  intro Fl KL U ab H Q d hP z
  exact (H.map d).val.app (op z.base)
    (((U.mapDerivedCategoryCompHomologyFunctorIso 1).hom.app KL).hom.app (op z.base)
      (picardPointClass ab hP z))

end HodgeAtoms.Stack
