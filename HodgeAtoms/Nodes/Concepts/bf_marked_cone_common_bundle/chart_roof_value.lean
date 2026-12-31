module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chosen_class
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.class_value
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
/-- The global class at a point identified with a representative chart
point is the restriction of the corresponding module section. -/
theorem markedChartRoofValue (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) (L : DerivedCategory (SheafOfModules.{1} (ringCatSheaf Rₑ)))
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
  ∀ (V : AsSmall.{1} F.CoGrothendieck)
    [HasSheafify (J.over V) AddCommGrpCat.{1}]
    [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} (SheafOfModules.{1} ((ringCatSheaf R𝒻).over V))]
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{1} (ringCatSheaf R𝒻) V)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{1} (ringCatSheaf R𝒻) V)]
    [(SheafOfModules.overFunctor.{1} (ringCatSheaf R𝒻) V).Additive],
  let S₁ := SheafOfModules.overFunctor.{1} (ringCatSheaf R𝒻) V
  let F₁ := SheafOfModules.toSheaf.{1} ((ringCatSheaf R𝒻).over V)
  let R₁ := J.overPullback AddCommGrpCat.{1} V
  let H₁ := DerivedCategory.homologyFunctor (SheafOfModules.{1} ((ringCatSheaf R𝒻).over V)) 1
  let H₀ := DerivedCategory.homologyFunctor Fl 1
  ∀ (P Q : DerivedCategory Fl) (cmp : KL ≅ P) (d : KL ⟶ Q)
    (hP : IsPicardStackOf abDerived Pic(hX, L)) (W : Over V)
    (x : sliceQuotientObjects J A.left A.right A.hom W.left)
    (z : (Pic(hX, L)).CoGrothendieck)
    (r : z ⟶ (⟨W.left, (representativeMap.app ⟨op W.left⟩).toFunctor.obj x⟩ :
      (Pic(hX, L)).CoGrothendieck))
    (σ : S₁ ⋙ F₁ ≅ forgetAb ⋙ R₁), (∀ M, σ.hom.app M = 𝟙 _) →
    ∀ {M : SheafOfModules.{1} ((ringCatSheaf R𝒻).over V)}
      (y : M ⟶ H₁.obj (S₁.mapDerivedCategory.obj P)) (m : M.val.obj (op W)),
    (∀ (γ : cokernel A.hom ⟶ H.obj (G.obj P))
        (h : Krep = (DerivedCategory.Q (C := Fl)).objPreimage KL),
      cokernel.π A.hom ≫ γ =
        derivedCycleClass K (kernel.ι (K.d 1 2)) (kernel.condition _) ≫
          H.map (forgetAb.mapDerivedCategoryFactors.inv.app Krep ≫ G.map
            (eqToIso (congrArg (DerivedCategory.Q (C := Fl)).obj h) ≪≫
              DerivedCategory.Q.objObjPreimageIso KL ≪≫ cmp).hom) →
      quotientObjectValue γ W.left x =
        (F₁.map y ≫ homologySquare S₁ F₁ forgetAb R₁ σ P).hom.app (op W) m) →
    (H₀.map d).val.app (op z.base)
      (((forgetAb.mapDerivedCategoryCompHomologyFunctorIso 1).hom.app KL).hom.app (op z.base)
        (picardPointClass abDerived hP z)) =
    (H₀.obj Q).val.map r.base.op
      ((y ≫ H₁.map (S₁.mapDerivedCategory.map (cmp.inv ≫ d)) ≫
        (S₁.mapDerivedCategoryCompHomologyFunctorIso 1).hom.app Q).val.app (op W) m) := by
  intro hr J Fl KL forgetAb abDerived K A G H V _ _ _ _ _ _ S₁ F₁ R₁ H₁ H₀ P Q cmp d hP W x z r σ hσ M y m hy
  have hx := markedChosenClass F hF hStk site hX L Krep representativeMap hr P cmp hP W.left x _ hy
  have he := markedChartClassValue V (ringCatSheaf R𝒻) cmp d σ hσ y W m _ hx
  let f := (forgetAb.mapDerivedCategoryCompHomologyFunctorIso 1).hom.app KL ≫ forgetAb.map (H₀.map d)
  rw [picardPointClass_of_hom _ hP r, ← he]
  exact NatTrans.naturality_apply f.hom r.base.op _

end HodgeAtoms.Stack
