module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.RefinedGysinGeometry
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
import all HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsConormalChartCompatible
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.compatible_chart_cover
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.z_chart_formula
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_normal_to_cone
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.pullback_bundle.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.closed_immersion_twoFibreProductFst
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.cone_composite
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.cone_embedding.cone_embedding
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.finite_family
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Construct the refined Gysin diagram from a rank d normal module with
natural conormal identifications on the étale charts of the immersion. -/
theorem refinedGysinGeometry_of_etaleNormalCharts
    {K : Type u} [Field K]
    {Y' Y Z : StackOver (Spec (CommRingCat.of K))}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (hZ : IsSeparatedDMFiniteType Z) (i : StackOver.Hom Y' Y) (g : StackOver.Hom Z Y)
    (d : ℕ) (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i))
    (N : StackFiniteLocallyFreeModule Y'.X)
    (hNrank : ∀ (x : Pseudofunctor.CoGrothendieck Y'.X.toSchPseudofunctor) (t : x.base),
      (N.pullback x).rank t = d)
    (qe : ∀ (A : ClosedBaseChangeChart i.left),
      IsRepresentableWith (HoldsViaSome @Etale) A.t →
      ((N.pullback A.u).dual.obj ⟶ A.immersion.conormal.obj))
    (hqe_iso : ∀ (A : ClosedBaseChangeChart i.left)
      (hA : IsRepresentableWith (HoldsViaSome @Etale) A.t), IsIso (qe A hA))
    (hqe_nat : ∀ (A' A : ClosedBaseChangeChart i.left)
      (hA' : IsRepresentableWith (HoldsViaSome @Etale) A'.t)
      (hA : IsRepresentableWith (HoldsViaSome @Etale) A.t)
      (a : A'.u ⟶ A.u) (b : schemePointObject A'.t ⟶ schemePointObject A.t)
      (_ : (Pseudofunctor.CoGrothendieck.map i.left).map a ≫ A.arrow = A'.arrow ≫ b)
      (sq : IsPullback A'.immersion a.base b.base A.immersion),
      (Scheme.Modules.pullback a.base).map (qe A hA) ≫ conormalCartesianMap sq =
        (dualPullbackIsoOfIso a.base (N.pullback A.u) (N.pullback A'.u)
          (stackFiniteLocallyFree_trans N a)).hom ≫ qe A' hA') :
    Nonempty (RefinedGysinGeometry i g d hW) := by
  have hiC := ((isStackRegularClosedImmersionOfCodimension_iff d i.left).mp hi).1
  have hw := isClosedImmersion_twoFibreProductFst i g hiC
  obtain ⟨D₀, hD₀, -⟩ := exists_finiteDeformationFamily i hiC hY
  obtain ⟨D, hD, hparameterFlat, hopenProduct, hopenFlat, hopenDim, hconeFinite⟩ :=
    exists_finiteDeformationFamily (StackOver.twoFibreProductFst g i) hw hZ
  obtain ⟨baseBundle, hbaseSec⟩ :=
    exists_algebraicVectorBundleTotalSpaceZeroSection_sec Y'.X hY'.1 d N hNrank
  obtain ⟨bundle, pullbackMap, hnormalFinite, hnormalFlat, hnormalDim, hpullbackCart, hPull⟩ :=
    refinedGysinPullbackBundle hW hY' (StackOver.twoFibreProductSnd g i) N baseBundle hbaseSec
  obtain ⟨baseNormalToCone, l, -, -, ⟨hl⟩, hbaseNormalIsCone, hYchart⟩ :=
    exists_baseNormalToCone_of_etale hY'.1 hY.1 i d hi D₀ N baseBundle hbaseSec qe hqe_iso hqe_nat
  obtain ⟨toOriginalCone, hnormalIsPullback, ⟨e⟩⟩ :=
    exists_toOriginalCone_coneComparison i g hW hY'.1 D₀ N baseBundle bundle
      baseNormalToCone hbaseNormalIsCone pullbackMap hpullbackCart
  obtain ⟨deformationMap, hdeformationParameter, hdeformationProjection,
    embed, hembedClosed, ⟨ec⟩, ⟨ef⟩⟩ :=
    exists_coneEmbedding i g hY hZ D₀ D hD₀ hD toOriginalCone
      (bundleProj hW.1 bundle) hnormalIsPullback
  have hchart : IsConormalChartCompatible i g hW D D₀ hY'.1 N baseBundle
      baseNormalToCone bundle embed := by
    unfold IsConormalChartCompatible
    refine ⟨exists_refinedGysin_chartCover i g hY hZ hiC hw, ?_⟩
    intro T t ht U j hj u hu
    obtain ⟨κ, hk⟩ := hYchart T t ht U j u hu
    refine ⟨κ, hk, ?_⟩
    have he := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) embed.left e)
      (D₀.zero.inclusionOver D₀.total).left ≪≫ ef
    refine exists_refinedGysin_zChartFormula i g hW D D₀ hY'.1 N baseBundle
      baseNormalToCone bundle embed hY'.2.1 l.left hl pullbackMap.left ?_
      deformationMap hdeformationParameter hdeformationProjection he ec T t U j u κ hk
    obtain ⟨α, H⟩ := hPull
    intro y
    refine ⟨(Pseudofunctor.CoGrothendieck.mapCompIso bundle.proj
                (StackOver.twoFibreProductSnd g i).left).inv.app y ≫
              (totalModificationComponent α.symm y).hom ≫
              (Pseudofunctor.CoGrothendieck.mapCompIso pullbackMap.left
                baseBundle.proj).hom.app y, ?_, H y⟩
    change 𝟙 y.base ≫ 𝟙 y.base ≫ 𝟙 y.base = 𝟙 y.base
    rw [Category.id_comp, Category.id_comp]
  let baseCentreDM : IsDeligneMumford Y'.X := hY'.1
  refine ⟨{
    deformation := D
    baseDeformation := D₀
    deformationFinite := hD
    parameterFlat := hparameterFlat
    openProduct := hopenProduct
    openFlat := hopenFlat
    openDim := hopenDim
    coneFinite := hconeFinite
    baseCentreDM := baseCentreDM
    baseNormalModule := N
    baseBundle := baseBundle
    baseNormalToCone := baseNormalToCone
    baseNormalIsCone := hbaseNormalIsCone
    bundle := bundle
    normalFinite := hnormalFinite
    normalFlat := hnormalFlat
    normalDim := hnormalDim
    pullbackBundleMap := pullbackMap
    pullbackBundleUniversal := hPull
    toOriginalCone := toOriginalCone
    toOriginalConeFactor := ⟨e⟩
    normalIsPullback := hnormalIsPullback
    deformationMap := deformationMap
    deformationParameter := hdeformationParameter
    deformationProjection := hdeformationProjection
    embed := embed
    embedClosed := hembedClosed
    embedProper := isProperMorphismDMStacks_of_isClosedImmersion
      hconeFinite hnormalFinite embed hembedClosed
    embedOverCentre := ⟨ec⟩
    embedIsSpecialFibre := ⟨ef⟩
    chartConormalCompatibility := hchart }⟩

end HodgeAtoms.Stack
