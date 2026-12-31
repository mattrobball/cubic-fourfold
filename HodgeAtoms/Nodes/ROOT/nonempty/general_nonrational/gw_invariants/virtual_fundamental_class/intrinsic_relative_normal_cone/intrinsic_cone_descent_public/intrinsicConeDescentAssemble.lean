module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.intrinsicConeDescentData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_unit_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison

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
/-- Pure assembly of `IntrinsicConeDescentData` on arbitrary local cone data from canonical chart
facts, realized cone descent, derived-dual linear Picard equivalence, and normal-sheaf action
model comparison. -/
theorem intrinsicConeDescentAssemble.{u₁, u₂} {Base : Scheme.{0}}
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
    (localData : Σ chartModel : CotangentNormalSheafCharts p (StackOver.ofSlice F hF hStk).toBase,
      RelativeConeLocalInclusions chartModel)
    (hCanon : RelativeConeChartsCanonical S p localData.1 localData.2 hS a)
    (hReal : ∃ (C : StackInGroupoids.{0})
      (πC : StackInGroupoids.Hom C (StackOver.ofSlice F hF hStk).X)
      (ι : StackInGroupoids.Hom C localData.1.normal) (_hι : IsClosedImmersion ι)
      (actC : HodgeAtoms.Cones.PointedContractingA1Action (StackOver.ofSlice F hF hStk).X
        C πC (StackOver.ofSlice F hF hStk).toBase),
      realizesIntrinsicConeDescent.{u₁, u₂} localData.1 localData.2 πC ι actC)
    (Pflat : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat.{1, 2})
    (hPflat : Pflat = dmStackDualPicard F hF hStk site hX
      (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
      (A.cotangentObject hX hS))
    (trunc : Arrow Modules(FlatRing(site)))
    (hTrunc : trunc = (goodTruncationArrow Modules(FlatRing(site))).obj
      ((DerivedCategory.Q (C := Modules(FlatRing(site)))).objPreimage
        ((DmStackDualComplex F hF hStk site hX
          (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
          (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj
            (op (A.cotangentObject hX hS)))))
    (moduleLinear : StructureSheafLinearPicardStack FlatTopology(F, site) FlatRing(site)
      (abelianQuotientStack FlatTopology(F, site)
        ((SheafOfModules.toSheaf (ringCatSheaf FlatRing(site))).obj trunc.left)
        ((SheafOfModules.toSheaf (ringCatSheaf FlatRing(site))).obj trunc.right)
        ((SheafOfModules.toSheaf (ringCatSheaf FlatRing(site))).map trunc.hom)))
    (hMod : moduleLinear = (moduleQuotient_linearPicard FlatRing(site) trunc.hom).choose)
    (linearFlat : StructureSheafLinearPicardStack FlatTopology(F, site) FlatRing(site) Pflat)
    (picardModel : PicardStackMorphism Pflat _
      (fun z => linearFlat.monoidal z.as.unop)
      (fun z => moduleLinear.monoidal z.as.unop)
      (fun z => linearFlat.symmetric z.as.unop)
      (fun z => moduleLinear.symmetric z.as.unop)
      (fun f => linearFlat.restrictionMonoidal f)
      (fun f => moduleLinear.restrictionMonoidal f))
    (hDer : hasDerivedLinearPicardEquivalence F hF hStk site hX
      (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) (A.cotangentObject hX hS)
      Pflat hPflat trunc hTrunc moduleLinear hMod linearFlat)
    (hMatches : linearPicardComparisonMatchesDerived F hF hStk site hX
      (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) (A.cotangentObject hX hS)
      Pflat hPflat trunc hTrunc moduleLinear hMod linearFlat picardModel)
    (hModel :
      let O := FlatRing(site)
      let J := FlatTopology(F, site)
      let Fbig := (F.comp (catULift.{1})).comp (catObjectULift.{2})
      let forgetBig := Pseudofunctor.CoGrothendieck.forget Fbig
      let Jbig := forgetBig.inducedTopology (Scheme.fppfTopology.over Base)
      let Rbase := (commRingSheafUniverseLift.{1, 0, 0, 1}
        (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).obj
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
            TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1} (scalarProdSnd Rbase Fbig) projection ≫
              projection ∧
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
                    reindexTotal.functor)))) :
    ∃ descent : IntrinsicConeDescentData.{u₁, u₂} F hF hStk site S hS smoothS finiteS
        p pOver relativeDM finiteX joint a hX A,
      descent.coneWitness.localData = localData := by
  subst hPflat hTrunc hMod
  refine hModel.elim fun eSite h2 => ?_
  refine h2.elim fun hR h2 => h2.elim fun rSite h2 => h2.elim fun hSite h2 => ?_
  refine h2.2.2.elim fun reindexTotal h2r => ?_
  refine h2r.2.2.2.2.elim fun model h2m => ?_
  refine h2m.2.elim fun comparison h2c => ?_
  refine hReal.elim fun C h3 => ?_
  refine h3.elim fun πC h3 => h3.elim fun ι h3 => h3.elim fun hι h3 => ?_
  refine h3.elim fun actC hreal => ?_
  let Fbig := (F.comp (catULift.{1})).comp (catObjectULift.{2})
  let siteData : IntrinsicConeDescentSiteData F hF hStk site := {
    eSite := eSite
    hR := hR
    rSite := rSite
    hSite := hSite
    forgetEq := h2.1
  }
  let linearData : IntrinsicConeDescentLinearData F hF hStk site S hS p hX A siteData := {
    linearFlat := linearFlat
    hasDerived := hDer
  }
  let linearPicard :=
    (linearPicard_siteEquivalence siteData.eSite siteData.hSite ⟨_, siteData.hR⟩
      (FlatRing(site)) siteData.rSite
      (dmStackDualPicard F hF hStk site hX
        (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
        (A.cotangentObject hX hS)) linearData.linearFlat).choose
  let picardData : IntrinsicConeDescentPicardData F hF hStk site S hS p hX A
      siteData linearData := {
    linearPicard := linearPicard
    linearPicardEq := rfl
  }
  let reindexData : IntrinsicConeDescentReindexData F hF hStk site S hS p hX A
      siteData linearData linearPicard := {
    reindexTotal := reindexTotal
    reindexFunctor := h2r.1
    zeroEq := h2r.2.1
    scalarEq := h2r.2.2.1
    stackEq := h2r.2.2.2.1
  }
  let setupData : IntrinsicConeDescentSetupData F hF hStk site S hS p hX A := {
    siteData := siteData
    linear := linearData
    picard := picardData
    reindex := reindexData
  }
  let coneWitness : IntrinsicConeDescentConeWitnessData F hF hStk site S hS smoothS
      finiteS p pOver relativeDM finiteX joint a hX A := {
    coneWithAction := ⟨⟨localData.1.normal, localData.1.projection,
      model.functor ⋙
        totalStackComparison (X := Fbig)
          (eSite.functor.op.toPseudofunctor.comp
            (dmStackDualPicard F hF hStk site hX
              (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
              (A.cotangentObject hX hS))) ⋙
        reindexTotal.functor,
      C, πC, ι, hι⟩, actC⟩
    localData := localData
  }
  let coneEq : IntrinsicConeDescentConeEqData F hF hStk site S hS smoothS finiteS
      p pOver relativeDM finiteX joint a hX A coneWitness := {
    canonical := hCanon
    ambientEq := rfl
    ambientProjectionEq := rfl
  }
  let modelData : IntrinsicConeDescentModelData F hF hStk site S hS smoothS finiteS
      p pOver relativeDM finiteX joint a hX A setupData coneWitness coneEq := {
    model := model
    ambientComparisonEq := rfl
    projectionIso := h2m.1
    isAlgN := h2.2.1
    scalarComparison := ⟨comparison, h2c.1, h2c.2.1⟩
  }
  let realizationData : IntrinsicConeDescentRealizationData.{u₁, u₂} F hF hStk site S hS smoothS
      finiteS p pOver relativeDM finiteX joint a hX A coneWitness coneEq := {
    realizes := hreal
    chartClause := h2c.2.2 hMatches
  }
  exact ⟨{
    setup := setupData
    coneWitness := coneWitness
    coneEq := coneEq
    model := modelData
    realization := realizationData
  }, rfl⟩

end HodgeAtoms.Stack
