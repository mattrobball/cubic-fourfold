module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.flat_section_comparison
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dual_section_class

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open MonoidalCategory MonoidalClosed
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks CategoryTheory.uliftCategory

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
set_option quotPrecheck false in
local notation "bC" => sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} (Pseudofunctor.CoGrothendieck F))
set_option quotPrecheck false in
local notation "et(" N ")" => (SheafOfModules.restrictScalars (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
  (stackFiniteLocallyFree_toEtale N)

variable [GrothendieckTopology.HasSheafCompose J𝒻(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
  [HasSheafify J𝒻(F, site) AddCommGrpCat.{1}] [GrothendieckTopology.WEqualsLocallyBijective J𝒻(F, site) AddCommGrpCat.{1}]
  [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R𝒻(site)))]
  [HasDerivedCategory.{1} (Sheaf J𝒻(F, site) AddCommGrpCat.{1})]

set_option quotPrecheck false in
local notation "dual(" h ", " E ")" => (SheafOfModules.toSheaf (ringCatSheaf R𝒻)).mapDerivedCategory.obj
  ((DmStackDualComplex F hF hStk site h (bigFlatToSmallEtaleRingedTopos F hF hStk site h)
    (HodgeAtoms.derivedSheafMonoidalClosedData R𝒻)).obj (op E))

variable (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)

set_option backward.isDefEq.respectTransparency false in
/-- A restriction of the class of a dual section can be computed along any factorization
of the composite through another point of the stack. -/
theorem IsDualSectionClass.of_factor {K : DerivedCategory (SheafOfModules.{1} (ringCatSheaf Rₑ))}
    {P : GlobalTwoTermPresentation Xₛ hX K}
    {c : ∀ N : StackFiniteLocallyFreeModule Xₛ,
        N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅
          (bC).op ⋙ ((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).obj
              ((Sheaf.modulePullback Rₑ R𝒻 (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)).obj et(N))).obj}
    {N₁ : StackFiniteLocallyFreeModule Xₛ} {b₁ : et(N₁) ≅ P.neg.dual}
    {W W' : AsSmall.{1} (Pseudofunctor.CoGrothendieck F)}
    {cl : ((DerivedCategory.homologyFunctor (Sheaf J𝒻 AddCommGrpCat.{1}) 1).obj dual(hX, K)).obj.obj (op W)}
    {x y : (Xₛ).toSchPseudofunctor.CoGrothendieck} {m : N₁.carrier.val.obj (op x)} {κ : W ⟶ (bC).obj x}
    (h : IsDualSectionClass F hF hStk site hX P W cl (flatDualSection F hF hStk site hX c b₁ m κ))
    (ξ : W' ⟶ W) (κ' : W' ⟶ (bC).obj y) (ζ : y ⟶ x) (hξ : ξ ≫ κ = κ' ≫ (bC).map ζ) :
    IsDualSectionClass F hF hStk site hX P W'
      (((DerivedCategory.homologyFunctor (Sheaf J𝒻 AddCommGrpCat.{1}) 1).obj dual(hX, K)).obj.map ξ.op cl)
      (flatDualSection F hF hStk site hX c b₁ (show N₁.carrier.val.obj (op y) from N₁.carrier.val.map ζ.op m) κ') := by
  have h₁ := h.map F hF hStk site ξ
  rw [flatDualSection_comp, hξ, flatDualSection_comp_map] at h₁
  exact h₁

end HodgeAtoms.Stack
