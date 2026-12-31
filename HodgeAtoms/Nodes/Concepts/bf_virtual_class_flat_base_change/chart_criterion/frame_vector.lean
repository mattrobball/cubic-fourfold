module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.flat_section_comparison
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve.chart_point
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.point_chart
public section

set_option autoImplicit false
set_option cleanup.letToHave false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory MonoidalClosed
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory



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
local notation "chartPt(" A ")" =>
  Functor.elementsMk (A).object.V.obj (op (A).U) ((A).chart.inv.hom.app (op (A).U) (𝟙 (A).U))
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
  [HasSheafify J𝒻(F, site) AddCommGrpCat.{1}]
  [GrothendieckTopology.WEqualsLocallyBijective J𝒻(F, site) AddCommGrpCat.{1}]

set_option backward.isDefEq.respectTransparency false in
/-- Evaluate a dual frame section transported by precomposition over an embedding chart at a flat test
whose image is the marked chart point. -/
theorem chartFrameDual_pointValue (hX : IsDeligneMumford Xₛ)
    (c : ∀ N : StackFiniteLocallyFreeModule Xₛ,
        N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅
          (bC).op ⋙ ((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).obj
              ((Sheaf.modulePullback Rₑ R𝒻 (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)).obj et(N))).obj)
    (hc : IsFlatSectionComparison F hF hStk site hX c)
    {N : StackFiniteLocallyFreeModule Xₛ} {D : SheafOfModules.{1} (ringCatSheaf Rₑ)} (b : et(N) ≅ D.dual)
    {D' : SheafOfModules.{1} (ringCatSheaf Rₑ)} (E : D' ≅ D)
    {Y : StackInGroupoids.{0}} {φ : StackInGroupoids.Hom Xₛ Y}
    (chart : RelativeConeEmbeddingChart φ) :
  let A := normalSheafChartEtaleObject chart
  let Q := (schemeChartToBigFlat F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).obj A
  let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
  let d := (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hX).choose
  ∀ (W : Over Q) (P : (v.geometric.L.obj ((presheafToSheaf (etaleTopology (Xₛ).toSchPseudofunctor) (Type 1)).obj
      (yoneda.obj A.object))).obj.obj (op ((schemeChartToBigFlat F ⋙ AsSmall.up).obj A)))
    (_hp : (geometricChartComparison (inducedFunctor
        (fun A : SchemeChartEtaleObjectData (sliceExtension F) => A.object))
        (schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} _))
        v.geometric d A).hom.app (op ((schemeChartToBigFlat F ⋙ AsSmall.up).obj A)) P =
      ((sheafificationAdjunction _ (Type 1)).unit.app (yoneda.obj
        ((schemeChartToBigFlat F ⋙ AsSmall.up).obj A))).app
          (op ((schemeChartToBigFlat F ⋙ AsSmall.up).obj A)) (𝟙 _))
    (B : Over A.object)
    (p : (v.geometric.L.obj ((presheafToSheaf (etaleTopology (Xₛ).toSchPseudofunctor) (Type 1)).obj
      (yoneda.obj B.left))).obj.obj (op W.left))
    (_ : (v.geometric.L.map ((presheafToSheaf (etaleTopology (Xₛ).toSchPseudofunctor) (Type 1)).map
          (yoneda.map B.hom))).hom.app (op W.left) p =
      (v.geometric.L.obj ((presheafToSheaf (etaleTopology (Xₛ).toSchPseudofunctor) (Type 1)).obj
        (yoneda.obj A.object))).obj.map W.hom.op P)
    (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier A.object))
    (t : N.carrier.val.obj (op chart.point))
    (_ : s.1 (Functor.elementsMk A.object.V.obj (op chart.U) (𝟙 chart.U)) = t)
    (κ : W.left ⟶ Q) (_ : κ = W.hom),
    modulePullbackPointValue (R := Rₑ) (S := R𝒻) v D'.dual p (((pre E.hom).app (𝟙_ _)).val.app (op B.left)
      (D.dual.val.map B.hom.op (b.hom.val.app (op A.object)
        (stackFiniteLocallyFree_toEtaleSection N (op A.object) s)))) =
    flatDualSection F hF hStk site hX c (b ≪≫ SheafOfModules.dualIso.{1} (R := Rₑ) E.symm) (x := chart.point) t κ := by
  intro A Q v d W P hp B p h s t ht κ hk
  have r := flatDualSection_pointValue_chart F hF hStk site hX c hc b (SheafOfModules.dualIso.{1} (R := Rₑ) E.symm) chart W P hp B p h s t ht κ hk
  rw [SheafOfModules.dualIso_hom.{1} (R := Rₑ) E.symm] at r
  exact r

end HodgeAtoms.Stack
