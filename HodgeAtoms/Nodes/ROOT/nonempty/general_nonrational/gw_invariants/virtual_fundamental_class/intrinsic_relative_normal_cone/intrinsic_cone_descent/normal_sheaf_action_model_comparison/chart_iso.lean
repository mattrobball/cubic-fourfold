module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.realizes_cone_chart_picard_comparison
public import Mathlib.CategoryTheory.Whiskering

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

set_option cleanup.letToHave false in
/-- Transport `RealizesConeChartPicardComparison` along an isomorphism of the ambient
comparison functors. -/
theorem RealizesConeChartPicardComparison.ofIso
    {Base : Scheme.{0}} {S : StackInGroupoids.{0}}
    (hS : IsAlgebraicStack S)
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site)
      (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (EtaleRing(F, hF, hStk))))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (FlatRing(site))))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (p : StackInGroupoids.Hom (StackOver.ofSlice F hF hStk).X S)
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (A : RelativeDmCotangentPresentation p)
    (chartModel : CotangentNormalSheafCharts p (StackOver.ofSlice F hF hStk).toBase)
    (chart : RelativeConeEmbeddingChart p)
    (Krep : CochainComplex (SheafOfModules.{1} (ringCatSheaf (FlatRing(site)))) ℤ)
    (representativeMap :
      let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
      let forgetAb := SheafOfModules.toSheaf (ringCatSheaf (FlatRing(site)))
      let additiveK := (forgetAb.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep
      picardStackOfComplex FlatTopology(F, site) additiveK ⟶
        dmStackDualPicard F hF hStk site hX v (A.cotangentObject hX hS))
    (n n' :
      let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
      chartModel.normal.toSchPseudofunctor.CoGrothendieck ⥤
        (dmStackDualPicard F hF hStk site hX v (A.cotangentObject hX hS)).CoGrothendieck)
    (i : n' ≅ n)
    (h : RealizesConeChartPicardComparison hS F hF hStk site p hX a A chartModel chart Krep
      representativeMap n) :
    RealizesConeChartPicardComparison hS F hF hStk site p hX a A chartModel chart Krep
      representativeMap n' := by
  refine ⟨?_⟩
  obtain ⟨hG, dQC, hdQC, hRest⟩ := h.agrees
  refine ⟨hG, dQC, hdQC, ?_⟩
  obtain ⟨rEt, rFl, eEt, eFl, vU, square, restrictionEt, restrictionFl,
    hNormEt, hNormFl, hRest₂⟩ := hRest
  refine ⟨rEt, rFl, eEt, eFl, vU, square, restrictionEt, restrictionFl,
    hNormEt, hNormFl, ?_⟩
  obtain ⟨qEq, restrictedLinear, cmp, geometricQuotient, hRest₃⟩ := hRest₂
  refine ⟨qEq, restrictedLinear, cmp, geometricQuotient, ?_⟩
  obtain ⟨hAtlas, hPoint, hRoof, hNonempty⟩ := hRest₃
  refine ⟨hAtlas, hPoint, hRoof, ?_⟩
  obtain ⟨e⟩ := hNonempty
  exact ⟨Functor.isoWhiskerLeft _ i ≪≫ e⟩

end HodgeAtoms.Stack
