module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_atlas_chart_canonical.api
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.realizes_obstruction_theory_cone_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.intrinsicConeDescent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.reindexTotal
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_equivalence
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_over

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u₁ u₂

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

-- Comparing two copies of the derived Picard diagram that differ only in proof arguments must compare
-- the arguments, not unfold the diagram. Unfolding it takes minutes.
set_option allowUnsafeReducibility true in
attribute [local irreducible] transportComplexZero goodTruncationArrow abelianQuotientStack
  quotientPicardRestriction derivedPicardDiagram in
/-- A perfect obstruction theory `φ : E ⟶ L_{X/S}` for a morphism `p : X ⟶ S` from a
Deligne–Mumford slice stack to a smooth locally-of-finite-type algebraic stack over a
locally Noetherian base scheme `Base`,
with locally-of-finite-type Deligne–Mumford base changes and jointly surjective relative cone
embedding charts, realizes the intrinsic relative normal-cone embedding package. -/
@[blueprint "realizes_obstruction_theory_cone_embedding_of_perfect"]
theorem realizesObstructionTheoryConeEmbedding_of_perfect
    {Base : Scheme.{0}} [IsLocallyNoetherian Base]
    (S : StackOver Base)
    (hS : IsAlgebraicStack S.X)
    (smoothS : IsSmoothOver S)
    (finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S)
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
    (p : StackInGroupoids.Hom (StackOver.ofSlice F hF hStk).X S.X)
    (pOver : @Iso
      ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶
        (schemeStack Base).toSchPseudofunctor)
      inferInstance (p ≫ S.toBase) (StackOver.ofSlice F hF hStk).toBase)
    (relativeDM : ∀ (T : Scheme.{0})
      (t : StackInGroupoids.Hom (schemeStack T) S.X),
      IsDeligneMumford (twoFibreProductStack p t) ∧
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T))
    (finiteX : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      ⟨(StackOver.ofSlice F hF hStk).X, Pseudofunctor.StrongTrans.vcomp p S.toBase⟩)
    (joint : ∀ (T : Scheme.{0})
      (t : StackInGroupoids.Hom (schemeStack T) (StackOver.ofSlice F hF hStk).X) (x : T),
      ∃ (c : RelativeConeEmbeddingChart p)
        (R : SpaceRep c.toSource t)
        (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (a : SmoothAtlas S.X.toSchPseudofunctor)
    (A : RelativeDmCotangentPresentation p)
    (E : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (EtaleRing(F, hF, hStk)))))
    (hE : PerfectAmplitudeComplex (StackOver.ofSlice F hF hStk).X hX E)
    (φ : E ⟶ A.cotangentObject hX hS)
    (h0 : IsIso
      ((DerivedCategory.homologyFunctor
        (SheafOfModules.{1} (ringCatSheaf (EtaleRing(F, hF, hStk)))) 0).map φ))
    (hm1 : Epi
      ((DerivedCategory.homologyFunctor
        (SheafOfModules.{1} (ringCatSheaf (EtaleRing(F, hF, hStk)))) (-1)).map φ)) :
    RealizesObstructionTheoryConeEmbedding.{u₁, u₂} hS F hF hStk site p hX a A E φ := by
  let Fl := SheafOfModules.{1} (ringCatSheaf (FlatRing(site)))
  let KL : DerivedCategory.{1} Fl :=
    (DmStackDualComplex F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
      (HodgeAtoms.derivedSheafMonoidalClosedData
        (site.structureSheafAsSmall.{0, 1, 1}))).obj (op (A.cotangentObject hX hS))
  let KE : DerivedCategory.{1} Fl :=
    (DmStackDualComplex F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
      (HodgeAtoms.derivedSheafMonoidalClosedData
        (site.structureSheafAsSmall.{0, 1, 1}))).obj (op E)
  let KrepE : CochainComplex Fl ℤ := (DerivedCategory.Q (C := Fl)).objPreimage KE
  let o := Classical.choice (obstructionTheoryConeEmbedding.{u₁, u₂} S hS smoothS finiteS F hF hStk
    site p pOver relativeDM finiteX joint hX a A E hE φ h0 hm1)
  let d := o.descentData
  let md := o.mapData
  let localData := d.coneWitness.localData
  let ambientEq := d.coneEq.ambientEq
  let model := d.model.model
  refine d.realization.chartClause.elim fun chartData => ?_
  have hatlas : localData.1.targetAtlas = a :=
    RelativeConeChartsCanonical.targetAtlas_eq d.coneEq.canonical
  haveI : (totalStackComparison
      (d.setup.siteData.eSite.functor.op.toPseudofunctor.comp (dmStackDualPicard F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) (A.cotangentObject hX hS)))).IsEquivalence :=
    totalStackComparison_isEquivalence _
  let compEquiv : localData.1.normal.toSchPseudofunctor.CoGrothendieck ≌
      (dmStackDualPicard F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) (A.cotangentObject hX hS)).CoGrothendieck :=
    model.trans ((totalStackComparison
      (d.setup.siteData.eSite.functor.op.toPseudofunctor.comp (dmStackDualPicard F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) (A.cotangentObject hX hS)))).asEquivalence.trans
        d.setup.reindex.reindexTotal)
  let modelN : d.coneWitness.coneWithAction.1.ambient.toSchPseudofunctor.CoGrothendieck ≌
      (dmStackDualPicard F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) (A.cotangentObject hX hS)).CoGrothendieck :=
    ambientEq.symm ▸ compEquiv
  have key1 : ∀ {Z Z' : StackInGroupoids.{0}} (h : Z = Z')
      (E' : Z'.toSchPseudofunctor.CoGrothendieck ≌ (dmStackDualPicard F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) (A.cotangentObject hX hS)).CoGrothendieck)
      (f : Z.toSchPseudofunctor.CoGrothendieck ⥤ (dmStackDualPicard F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) (A.cotangentObject hX hS)).CoGrothendieck),
      ((h ▸ f) : Z'.toSchPseudofunctor.CoGrothendieck ⥤ (dmStackDualPicard F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) (A.cotangentObject hX hS)).CoGrothendieck) =
        E'.functor →
      ((h.symm ▸ E') : Z.toSchPseudofunctor.CoGrothendieck ≌
        (dmStackDualPicard F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) (A.cotangentObject hX hS)).CoGrothendieck).functor = f := by
    intro Z Z' h E' f hf
    subst h
    exact hf.symm
  have hfunN : modelN.functor = d.coneWitness.coneWithAction.1.ambientComparison :=
    key1 ambientEq compEquiv _ d.model.ambientComparisonEq
  obtain ⟨re', hre'fun, hre'forget⟩ :=
    coGrothendieckPrecompEquivalenceOfEquivalence d.setup.siteData.eSite (dmStackDualPicard F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) (A.cotangentObject hX hS))
  have hpre : d.setup.reindex.reindexTotal.functor ⋙ Pseudofunctor.CoGrothendieck.forget (dmStackDualPicard F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) (A.cotangentObject hX hS)) =
      Pseudofunctor.CoGrothendieck.forget _ ⋙ d.setup.siteData.eSite.functor := by
    rw [d.setup.reindex.reindexFunctor, ← hre'fun]
    exact hre'forget
  have ht : totalStackComparison (d.setup.siteData.eSite.functor.op.toPseudofunctor.comp (dmStackDualPicard F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) (A.cotangentObject hX hS))) ⋙
        d.setup.reindex.reindexTotal.functor ⋙ Pseudofunctor.CoGrothendieck.forget (dmStackDualPicard F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) (A.cotangentObject hX hS)) ⋙ AsSmall.down =
      Pseudofunctor.CoGrothendieck.map (totalStackProj
        (d.setup.siteData.eSite.functor.op.toPseudofunctor.comp (dmStackDualPicard F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) (A.cotangentObject hX hS)))) ⋙ d.setup.siteData.eSite.functor ⋙ AsSmall.down := by
    rw [← Functor.assoc d.setup.reindex.reindexTotal.functor
        (Pseudofunctor.CoGrothendieck.forget (dmStackDualPicard F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) (A.cotangentObject hX hS))) AsSmall.down,
      hpre,
      Functor.assoc (Pseudofunctor.CoGrothendieck.forget
        (d.setup.siteData.eSite.functor.op.toPseudofunctor.comp (dmStackDualPicard F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) (A.cotangentObject hX hS))))
        d.setup.siteData.eSite.functor AsSmall.down,
      ← Functor.assoc (totalStackComparison
        (d.setup.siteData.eSite.functor.op.toPseudofunctor.comp (dmStackDualPicard F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) (A.cotangentObject hX hS))))
        (Pseudofunctor.CoGrothendieck.forget
          (d.setup.siteData.eSite.functor.op.toPseudofunctor.comp (dmStackDualPicard F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) (A.cotangentObject hX hS))))
        (d.setup.siteData.eSite.functor ⋙ AsSmall.down),
      totalStackComparison_over]
  have e1 : compEquiv.functor ⋙ Pseudofunctor.CoGrothendieck.forget (dmStackDualPicard F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) (A.cotangentObject hX hS)) ⋙ AsSmall.down =
      model.functor ⋙ Pseudofunctor.CoGrothendieck.map (totalStackProj
        (d.setup.siteData.eSite.functor.op.toPseudofunctor.comp (dmStackDualPicard F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) (A.cotangentObject hX hS)))) ⋙ d.setup.siteData.eSite.functor ⋙ AsSmall.down :=
    congrArg (fun G => model.functor ⋙ G) ht
  have hcompIso : Nonempty (compEquiv.functor ⋙
        Pseudofunctor.CoGrothendieck.forget (dmStackDualPicard F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) (A.cotangentObject hX hS)) ⋙ AsSmall.down ≅
      Pseudofunctor.CoGrothendieck.map localData.1.projection ⋙
        sliceExtensionTotalComparison F) := by
    rw [e1]
    exact d.model.projectionIso
  have key2 : ∀ {Z Z' : StackInGroupoids.{0}} (h : Z = Z')
      (f : Z.toSchPseudofunctor.CoGrothendieck ⥤ (dmStackDualPicard F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) (A.cotangentObject hX hS)).CoGrothendieck)
      (g : Z'.toSchPseudofunctor.CoGrothendieck ⥤ (dmStackDualPicard F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) (A.cotangentObject hX hS)).CoGrothendieck)
      (π : StackInGroupoids.Hom Z (StackOver.ofSlice F hF hStk).X)
      (π' : StackInGroupoids.Hom Z' (StackOver.ofSlice F hF hStk).X),
      ((h ▸ f) : Z'.toSchPseudofunctor.CoGrothendieck ⥤ (dmStackDualPicard F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) (A.cotangentObject hX hS)).CoGrothendieck) = g →
      ((h ▸ π) : StackInGroupoids.Hom Z' (StackOver.ofSlice F hF hStk).X) = π' →
      Nonempty (g ⋙ Pseudofunctor.CoGrothendieck.forget (dmStackDualPicard F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) (A.cotangentObject hX hS)) ⋙ AsSmall.down ≅
        Pseudofunctor.CoGrothendieck.map π' ⋙ sliceExtensionTotalComparison F) →
      Nonempty (f ⋙ Pseudofunctor.CoGrothendieck.forget (dmStackDualPicard F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) (A.cotangentObject hX hS)) ⋙ AsSmall.down ≅
        Pseudofunctor.CoGrothendieck.map π ⋙ sliceExtensionTotalComparison F) := by
    intro Z Z' h f g π π' hf hπ hnon
    subst h
    rw [← hf, ← hπ] at hnon
    exact hnon
  have hoverN : Nonempty (modelN.functor ⋙
        Pseudofunctor.CoGrothendieck.forget (dmStackDualPicard F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) (A.cotangentObject hX hS)) ⋙ AsSmall.down ≅
      Pseudofunctor.CoGrothendieck.map d.coneWitness.coneWithAction.1.ambientProjection ⋙
        sliceExtensionTotalComparison F) := by
    rw [hfunN]
    exact key2 ambientEq _ _ _ _ d.model.ambientComparisonEq d.coneEq.ambientProjectionEq hcompIso
  have hoverX : Nonempty (o.mapData.core.model.functor ⋙
        Pseudofunctor.CoGrothendieck.forget
          (dmStackDualPicard F hF hStk site hX
            (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) E) ⋙ AsSmall.down ≅
      Pseudofunctor.CoGrothendieck.map o.imageCore.image.p ⋙ sliceExtensionTotalComparison F) :=
    smoothArtinModelOverPi (F := F) (hF := hF) (hStk := hStk) (site := site)
      (d := (goodTruncationArrow Fl).obj KrepE)
      (V := obstructionTargetEcal F hF hStk site hX E hE)
      (π := o.imageCore.image.p) (π' := o.imageCore.image.p)
      o.imageCore.image.contractionAction
      (dmStackDualPicard F hF hStk site hX
        (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) E)
      (dmStackDualPicardZero F hF hStk site hX
        (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) E)
      o.mapData.core.model o.imageAux.imageScalarComp rfl
  have hambientSquare :
      Nonempty (d.coneWitness.coneWithAction.1.ambientComparison ⋙
          Pseudofunctor.CoGrothendieck.map o.mapData.core.picardMap ≅
        Pseudofunctor.CoGrothendieck.map o.mapData.core.dualMap ⋙
          o.mapData.core.model.functor) := by
    rw [o.mapData.core.modelEq]
    exact o.mapData.core.ambientSquare
  refine ⟨(DerivedCategory.Q (C := Fl)).objPreimage KL, ?_⟩
  refine ⟨(DerivedCategory.Q (C := Fl)).objObjPreimageIso KL, ?_⟩
  refine ⟨KrepE, ?_⟩
  refine ⟨(DerivedCategory.Q (C := Fl)).objObjPreimageIso KE, ?_⟩
  refine ⟨chartData.G, ?_⟩
  refine ⟨chartData.chain, ?_⟩
  refine ⟨⟨rfl, (Iso.refl_trans _).symm⟩, ?_⟩
  refine ⟨chartData.assignment, ?_⟩
  refine ⟨chartData.representativeMap, ?_⟩
  refine ⟨d.coneWitness.coneWithAction, ?_⟩
  refine ⟨localData, ?_⟩
  refine ⟨ambientEq, ?_⟩
  refine ⟨modelN, ?_⟩
  refine ⟨obstructionTargetEcal F hF hStk site hX E hE, ?_⟩
  refine ⟨o.imageCore.image, ?_⟩
  refine ⟨o.mapData.core.model, ?_⟩
  refine ⟨o.mapData.core.picardMap, ?_⟩
  refine ⟨o.mapData.core.dualMap, ?_⟩
  refine ⟨o.imageCore.e, ?_⟩
  refine ⟨chartData.heq, ?_⟩
  refine ⟨hatlas, ?_⟩
  refine ⟨d.coneEq.ambientProjectionEq, ?_⟩
  refine ⟨hfunN, ?_⟩
  refine ⟨hoverN, ?_⟩
  refine ⟨d.model.isAlgN, ?_⟩
  refine ⟨obstructionTargetIsAlg F hF hStk site hX E hE, ?_⟩
  refine ⟨d.realization.realizes, ?_⟩
  refine ⟨chartData.charts, ?_⟩
  refine ⟨hoverX, ?_⟩
  refine ⟨o.mapData.core.derived, ?_⟩
  refine ⟨hambientSquare, ?_⟩
  refine ⟨o.imageCore.embeddingImage, ?_⟩
  refine ⟨o.mapData.core.closed, ?_⟩
  refine ⟨o.imageCore.imageProjectionIso, ?_⟩
  refine ⟨o.imageAux.eInclIso, ?_⟩
  refine ⟨o.imageAux.eProjIso, ?_⟩
  exact ⟨o.imageAux.imageScalarComp, trivial⟩

end HodgeAtoms.Stack
