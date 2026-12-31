module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_unit_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_linear_picard_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.intrinsicConeDescentAux
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_derived_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.realizes_cone_chart_picard_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.site_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.fbigIsStack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.totalStackIsStack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.zeroActionOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.reindexTotal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.intrinsic_cone_effective_descent_localalgebraic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.chosen
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.section_action_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.chart_transfer

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "Modules(" R ")" => SheafOfModules.{1} (ringCatSheaf R)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

set_option cleanup.letToHave false in
/-- Given a structure-sheaf-linear Picard structure `linearFlat` on `Pflat = dmStackDualPicard ...`
equipped with a scalar-compatible fibrewise-equivalence Picard morphism to `moduleLinear`,
the normal-sheaf stack `N` of the chosen local cone model is algebraic and admits a site
equivalence `eSite`, a ring-sheaf identification `rSite`, a reindexing equivalence between
`Pic.CoGrothendieck` and `Pflat.CoGrothendieck` whose functor is the canonical
`coGrothendieckPrecomp eSite.functor Pflat`, the projection identities and stack property for
`totalStack Pic`, a total-category equivalence `model : N ≃ totalStack Pic` compatible with the
projections to `X`, and action comparison maps identifying `actN` with the native scalar action
of the transported linear Picard stack on the unit, zero, and multiplication cells. If
`linearPicardComparisonMatchesDerived` holds for `picardModel`, the model's ambient comparison also
realizes the chartwise Picard comparison on every relative embedding chart for the derived
Picard assignment tied to `picardModel`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison"]
theorem normalSheafActionModelComparison {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site)
      (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (S : StackOver Base) (hS : IsAlgebraicStack S.X) (smoothS : IsSmoothOver S)
    (finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S)
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (pOver : p ≫ S.toBase ≅ (StackOver.ofSlice F hF hStk).toBase)
    (relativeDM : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) S.X),
      IsDeligneMumford (twoFibreProductStack p t) ∧
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T))
    (finiteX : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      ⟨(StackOver.ofSlice F hF hStk).X, Pseudofunctor.StrongTrans.vcomp p S.toBase⟩)
    (joint : ∀ (T : Scheme.{0})
      (t : StackInGroupoids.Hom (schemeStack T) (StackOver.ofSlice F hF hStk).X) (x : T),
      ∃ (c : RelativeConeEmbeddingChart p) (R : SpaceRep c.toSource t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (a : SmoothAtlas S.X.toSchPseudofunctor)
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (A : RelativeDmCotangentPresentation p)
    (Pflat : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat.{1, 2})
    (hPflat : Pflat = dmStackDualPicard F hF hStk site hX
      (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
      (A.cotangentObject hX hS))
    (trunc : Arrow Modules(FlatRing(site)))
    (hTrunc : trunc = (goodTruncationArrow Modules(FlatRing(site))).obj
      ((DerivedCategory.Q (C := Modules(FlatRing(site)))).objPreimage
        ((DmStackDualComplex F hF hStk site hX
          (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj
            (op (A.cotangentObject hX hS)))))
    (moduleLinear : StructureSheafLinearPicardStack FlatTopology(F, site) FlatRing(site)
      (abelianQuotientStack FlatTopology(F, site)
        ((SheafOfModules.toSheaf (ringCatSheaf FlatRing(site))).obj trunc.left)
        ((SheafOfModules.toSheaf (ringCatSheaf FlatRing(site))).obj trunc.right)
        ((SheafOfModules.toSheaf (ringCatSheaf FlatRing(site))).map trunc.hom)))
    (hMod : moduleLinear = (moduleQuotient_linearPicard FlatRing(site) trunc.hom).choose)
    (localData : Σ chartModel : CotangentNormalSheafCharts p (StackOver.ofSlice F hF hStk).toBase,
      RelativeConeLocalInclusions chartModel)
    (hLocalData : localData = (localConeClosedSubstack F hF hStk site hX S hS smoothS
      finiteS p finiteX pOver relativeDM A (fun c => c) joint a).choose)
    (linearFlat : StructureSheafLinearPicardStack FlatTopology(F, site) FlatRing(site) Pflat)
    (picardModel : PicardStackMorphism Pflat _
      (fun z => linearFlat.monoidal z.as.unop)
      (fun z => moduleLinear.monoidal z.as.unop)
      (fun z => linearFlat.symmetric z.as.unop)
      (fun z => moduleLinear.symmetric z.as.unop)
      (fun f => linearFlat.restrictionMonoidal f)
      (fun f => moduleLinear.restrictionMonoidal f))
    (hPicEquiv : ∀ z : AsSmall.{1} F.CoGrothendieck,
      (picardModel.toStrongTrans.app ⟨op z⟩).toFunctor.IsEquivalence)
    (scalarModel : PicardStackScalarCompatibility linearFlat moduleLinear picardModel) :
    let O := FlatRing(site)
    let J := FlatTopology(F, site)
    let Fbig := (F.comp (catULift.{1})).comp (catObjectULift.{2})
    let forgetBig := Pseudofunctor.CoGrothendieck.forget Fbig
    let Jbig := forgetBig.inducedTopology (Scheme.fppfTopology.over Base)
    let Rbase := (commRingSheafUniverseLift.{1, 0, 0, 1} (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).obj
    let N := localData.1.normal
    let πN := localData.1.projection
    let actN := localData.1.action
    ∃ (eSite : Fbig.CoGrothendieck ≌ AsSmall.{1} F.CoGrothendieck)
      (hR : Presheaf.IsSheaf Jbig (forgetBig.op ⋙ Rbase))
      (rSite : forgetBig.op ⋙ Rbase ≅ eSite.functor.op ⋙ O.obj)
      (hSite : eSite.functor.inducedTopology J = Jbig),
      eSite.functor ⋙ AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F = forgetBig ∧
      IsAlgebraicStack N ∧
      let Pic := eSite.functor.op.toPseudofunctor.comp Pflat
      let linearPicard :=
        (linearPicard_siteEquivalence eSite hSite ⟨_, hR⟩ O rSite Pflat linearFlat).choose
      let Nlarge := totalStack Pic
      let projection := totalStackProj Pic
      ∃ reindexTotal : Pseudofunctor.CoGrothendieck Pic ≌ Pseudofunctor.CoGrothendieck Pflat,
        reindexTotal.functor = coGrothendieckPrecomp eSite.functor Pflat ∧
        scalarZeroSection linearPicard ≫ projection = 𝟙 Fbig ∧
        (scalarInducedTotalStackAffineLineAction linearPicard).1 ≫ projection =
          TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1} (scalarProdSnd Rbase Fbig) projection ≫ projection ∧
        Nlarge.IsStack (Scheme.fppfTopology.over Base) ∧
        ∃ model : N.toSchPseudofunctor.CoGrothendieck ≌ Nlarge.CoGrothendieck,
          Nonempty (model.functor ⋙ Pseudofunctor.CoGrothendieck.map projection ⋙
              eSite.functor ⋙ AsSmall.down ≅
            Pseudofunctor.CoGrothendieck.map πN ⋙ sliceExtensionTotalComparison F) ∧
          ∃ comparison : IntrinsicConeActionComparisonMaps actN linearPicard
              (sliceExtensionTotalComparison F ⋙ AsSmall.up ⋙ eSite.inverse) model,
            intrinsicConeScalarUnitZeroComparison comparison ∧
            intrinsicConeScalarMulComparison comparison ∧
            (linearPicardComparisonMatchesDerived F hF hStk site hX
                (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) (A.cotangentObject hX hS)
                Pflat hPflat trunc hTrunc moduleLinear hMod linearFlat picardModel →
              ConeChartPicardClause F hF hStk site S hS p hX a A localData.1
              ((DmStackDualComplex F hF hStk site hX
                (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
                (HodgeAtoms.derivedSheafMonoidalClosedData
                  (site.structureSheafAsSmall.{0, 1, 1}))).obj
                (op (A.cotangentObject hX hS)))
              (Eq.mp (congrArg (fun P => localData.1.normal.toSchPseudofunctor.CoGrothendieck ⥤
                  P.CoGrothendieck) hPflat)
                (model.functor ⋙ totalStackComparison (X := Fbig) Pic ⋙
                  reindexTotal.functor))) := by
  have : ∀ S : Over Base, IsGroupoid (F.obj ⟨op S⟩) := fun S => hF _
  obtain ⟨reindexTotal, hreindexFunctor, -⟩ :=
    coGrothendieckPrecompEquivalenceOfEquivalence (cotangentBigFlatSiteEquivalence F) Pflat
  refine ⟨cotangentBigFlatSiteEquivalence F, cotangentBigFlatSiteEquivalence_isSheaf F,
    cotangentBigFlatSiteEquivalence_ringIso F site,
    cotangentBigFlatSiteEquivalence_inducedTopology F site,
    cotangentBigFlatSiteEquivalence_forget F, ?_, ?_⟩
  · exact intrinsicConeEffectiveDescentLocalNormalAlgebraic F hF hStk site S hS smoothS
      finiteS p pOver relativeDM finiteX joint a hX A localData hLocalData
  · refine ⟨reindexTotal, hreindexFunctor, ?_, ?_, ?_, ?_⟩
    · exact scalarZeroSection_vcomp_totalStackProj_eq_id _
    · exact scalarInducedAction_vcomp_totalStackProj _
    · exact totalStackPullbackIsStack _ (cotangentBigFlatSiteEquivalence F)
          (cotangentBigFlatSiteEquivalence_inducedTopology F site) Pflat
        (by rw [hPflat]
            exact dmStackDualPicard_isStack F hF hStk site hX _ _)
        (fun T => cotangentBigFlatSiteEquivalence_isGroupoid F T)
        (by rw [hPflat]
            intro x
            exact dmStackDualPicard_isGroupoid F hF hStk site hX _ _ _)
        (fbigIsStack F hF hStk)
    · subst moduleLinear
      subst trunc
      have moduleData := normalModuleActionOnSlice F hF hStk site S hS p a hX A localData.1
        (normalChosenPresentation F hF hStk site S hS smoothS finiteS p pOver relativeDM
          finiteX joint a hX A localData hLocalData).atRepresentative
      refine moduleData.elim fun m hm => ?_
      refine hm.elim fun C hC => ?_
      have change := normalChangePresentation F hF hStk (N := localData.1.normal)
        (π := localData.1.projection) localData.1.action site Pflat _
        _ linearFlat picardModel hPicEquiv scalarModel
        m C hC.1 hC.2.1
      refine change.elim fun model hmodel => ?_
      refine hmodel.elim fun comparison hcomp => ?_
      refine ⟨model, ?_, comparison, hcomp.1, hcomp.2.1, ?_⟩
      · let e := cotangentBigFlatSiteEquivalence F
        exact ⟨Functor.isoWhiskerRight comparison.projection.symm (e.functor ⋙ AsSmall.down) ≪≫
          Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map localData.1.projection ⋙ sliceExtensionTotalComparison F ⋙
            AsSmall.up) (Functor.isoWhiskerRight e.counitIso AsSmall.down)⟩
      · rw [hreindexFunctor]
        exact normalChartTransfer F hF hStk site S hS p a hX A localData.1 Pflat hPflat
          linearFlat picardModel hPicEquiv _ _ hcomp.2.2 hC.2.2

end HodgeAtoms.Stack
