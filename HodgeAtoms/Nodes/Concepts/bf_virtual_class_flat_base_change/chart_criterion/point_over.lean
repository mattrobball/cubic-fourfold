module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.flat_section_comparison
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.flat_section_comparison.point_value.api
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


/-- Evaluate the restricted and transported section at a test over a chart.
Only the image of the test point on the underlying chart is prescribed. -/
theorem flatDualSection_pointValue_over (hX : IsDeligneMumford Xₛ)
    (c : ∀ N : StackFiniteLocallyFreeModule Xₛ,
        N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅
          (bC).op ⋙ ((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).obj
              ((Sheaf.modulePullback Rₑ R𝒻 (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)).obj et(N))).obj)
    (hc : IsFlatSectionComparison F hF hStk site hX c)
    {N : StackFiniteLocallyFreeModule Xₛ} {D : SheafOfModules.{1} (ringCatSheaf Rₑ)} (b : et(N) ≅ D)
    {D' : SheafOfModules.{1} (ringCatSheaf Rₑ)} (e : D ≅ D')
    (A : SchemeChartEtaleObjectData (sliceExtension F))
    {W : AsSmall.{1} F.CoGrothendieck} (κ : W ⟶ (schemeChartToBigFlat F ⋙ AsSmall.up).obj A) :
  let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
  let d := (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hX).choose
  ∀ (P : (v.geometric.L.obj ((presheafToSheaf (etaleTopology (sliceExtension F)) (Type 1)).obj
      (yoneda.obj A.object))).obj.obj (op ((schemeChartToBigFlat F ⋙ AsSmall.up).obj A)))
    (_hp : (geometricChartComparison (inducedFunctor
        (fun A : SchemeChartEtaleObjectData (sliceExtension F) => A.object))
        (schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} _))
        v.geometric d A).hom.app (op ((schemeChartToBigFlat F ⋙ AsSmall.up).obj A)) P =
      ((sheafificationAdjunction _ (Type 1)).unit.app (yoneda.obj
        ((schemeChartToBigFlat F ⋙ AsSmall.up).obj A))).app
          (op ((schemeChartToBigFlat F ⋙ AsSmall.up).obj A)) (𝟙 _))
    (B : Over A.object)
    (p : (v.geometric.L.obj ((presheafToSheaf (etaleTopology (sliceExtension F)) (Type 1)).obj
      (yoneda.obj B.left))).obj.obj (op W))
    (_ : (v.geometric.L.map ((presheafToSheaf (etaleTopology (sliceExtension F)) (Type 1)).map
          (yoneda.map B.hom))).hom.app (op W) p =
      (v.geometric.L.obj ((presheafToSheaf (etaleTopology (sliceExtension F)) (Type 1)).obj
        (yoneda.obj A.object))).obj.map κ.op P)
    (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier A.object)),
    flatDualSection F hF hStk site hX c (b ≪≫ e)
      (x := etaleElemToCoGroth (Y := Xₛ) A.object chartPt(A)) (s.1 chartPt(A)) κ =
    modulePullbackPointValue v D' p (e.hom.val.app (op B.left)
      (D.val.map B.hom.op (b.hom.val.app (op A.object)
        (stackFiniteLocallyFree_toEtaleSection N (op A.object) s)))) := by
  intro v d P hp B p h s
  refine (flatDualSection_eq_restricted_pointValue F hF hStk site hX c hc (b ≪≫ e) A κ P hp s).trans ?_
  let y := b.hom.val.app (op A.object) (stackFiniteLocallyFree_toEtaleSection N (op A.object) s)
  refine Eq.symm ((congrArg (modulePullbackPointValue v D' p)
    (PresheafOfModules.naturality_apply e.hom.val B.hom.op y)).trans ?_)
  exact (modulePullbackPointValue_map v D' B.hom p (e.hom.val.app (op A.object) y)).trans
    (congrArg (fun q => modulePullbackPointValue v D' q (e.hom.val.app (op A.object) y)) h)

end HodgeAtoms.Stack
