module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_roof_value
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison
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

set_option backward.isDefEq.respectTransparency false in
/-- At a represented quotient point, the global class is the restriction of
the chart morphism evaluated on a section representing the point. -/
theorem markedAtlasClass (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) (L : DerivedCategory (SheafOfModules.{1} (ringCatSheaf Rₑ)))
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
    (hP : IsPicardStackOf abDerived Pic(hX, L))
    (σ : S₁ ⋙ F₁ ≅ forgetAb ⋙ R₁), (∀ M, σ.hom.app M = 𝟙 _) →
    ∀ (M : SheafOfModules.{1} ((ringCatSheaf R𝒻).over V))
      (N : Sheaf (J.over V) AddCommGrpCat.{1}) (δ : N ⟶ F₁.obj M),
    let BQ := abelianQuotientStack (J.over V) N (F₁.obj M) δ
    let P₀ := picardStackOfComplex J K
    let forgetSlice := sliceTotalComparison P₀ V ⋙ CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget P₀) V
    ∀ (u : BQ.CoGrothendieck) (φ : BQ ⟶ (Over.forget V).op.toPseudofunctor.comp P₀)
      (z : (Pic(hX, L)).CoGrothendieck)
      (_r : z ≅ (Pseudofunctor.CoGrothendieck.map φ ⋙ forgetSlice ⋙
        Pseudofunctor.CoGrothendieck.map representativeMap).obj u)
      (y : M ⟶ H₁.obj (S₁.mapDerivedCategory.obj P)) (m : M.val.obj (op u.base)),
      quotientObjectClass u.base
        (show sliceQuotientObjects (J.over V) N (F₁.obj M) δ u.base from u.fiber) =
          (cokernel.π δ).hom.app (op u.base) m →
    (∀ (γ : cokernel A.hom ⟶ H.obj (G.obj P))
        (h : Krep = (DerivedCategory.Q (C := Fl)).objPreimage KL),
      cokernel.π A.hom ≫ γ =
        derivedCycleClass K (kernel.ι (K.d 1 2)) (kernel.condition _) ≫
          H.map (forgetAb.mapDerivedCategoryFactors.inv.app Krep ≫ G.map
            (eqToIso (congrArg (DerivedCategory.Q (C := Fl)).obj h) ≪≫
              DerivedCategory.Q.objObjPreimageIso KL ≪≫ cmp).hom) →
      ∀ (W : Over V) (v : sliceQuotientObjects (J.over V) N (F₁.obj M) δ W)
        (m : (F₁.obj M).obj.obj (op W)), quotientObjectClass W v = (cokernel.π δ).hom.app (op W) m →
      quotientObjectValue γ W.left (show sliceQuotientObjects J A.left A.right A.hom W.left from
        (φ.app ⟨op W⟩).toFunctor.obj v) =
        (F₁.map y ≫ homologySquare S₁ F₁ forgetAb R₁ σ P).hom.app (op W) m) →
    ∃ j : z.base ≅ u.base.left,
    (H₀.map d).val.app (op z.base)
      (((forgetAb.mapDerivedCategoryCompHomologyFunctorIso 1).hom.app KL).hom.app (op z.base)
        (picardPointClass abDerived hP z)) =
    (H₀.obj Q).val.map j.hom.op
      ((y ≫ H₁.map (S₁.mapDerivedCategory.map (cmp.inv ≫ d)) ≫
        (S₁.mapDerivedCategoryCompHomologyFunctorIso 1).hom.app Q).val.app (op u.base) m) := by
  intro hr J Fl KL forgetAb abDerived K A G H V _ _ _ _ _ _ S₁ F₁ R₁ H₁ H₀ P Q cmp d hP σ hσ M N δ
  intro BQ P₀ forgetSlice u φ z r y m he hy
  let j : z.base ≅ u.base.left := (Pseudofunctor.CoGrothendieck.forget _).mapIso r
  refine ⟨j, ?_⟩
  exact markedChartRoofValue F hF hStk site hX L Krep representativeMap hr V P Q cmp d hP u.base
    ((φ.app ⟨op u.base⟩).toFunctor.obj u.fiber) z r.hom σ hσ y m
    (fun γ h hγ => hy γ h hγ u.base u.fiber m he)

end HodgeAtoms.Stack
