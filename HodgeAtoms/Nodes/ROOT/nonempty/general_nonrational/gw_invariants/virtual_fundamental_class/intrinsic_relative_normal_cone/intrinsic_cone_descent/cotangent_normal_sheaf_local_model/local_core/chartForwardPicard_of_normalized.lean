module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartForwardPicard
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardChartData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardPicardComparison

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

attribute [local instance] HasDerivedCategory.standard

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- A chart map represented along a normalized comparison of the dual quotient has the
required compatibility with the global derived-dual Picard stack. -/
theorem chartForwardPicard_of_normalized {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite _ F (fun T => hF (op T)))
    [locEt : HasDerivedCategory.{1} (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)))]
    [locFl : HasDerivedCategory.{1} (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (site.structureSheafAsSmall.{0, 1, 1})))]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (S : StackOver Base) (hS : IsAlgebraicStack S.X)
    (_smoothS : IsSmoothOver S)
    (_finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S)
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (_finiteX : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      ⟨(StackOver.ofSlice F hF hStk).X, Pseudofunctor.StrongTrans.vcomp p S.toBase⟩)
    (_pOver : p ≫ S.toBase ≅ (StackOver.ofSlice F hF hStk).toBase)
    (_relativeDM : ∀ (T : Scheme.{0}) (t : (schemeStack T).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor),
      IsDeligneMumford (twoFibreProductStack p t) ∧
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T))
    (A : RelativeDmCotangentPresentation p)
    {I : Type*} (charts : I → RelativeConeEmbeddingChart p)
    (_joint : ∀ (T : Scheme.{0})
      (t : (schemeStack T).toSchPseudofunctor ⟶ (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
      (x : T), ∃ (j : I) (R : SpaceRep (charts j).toSource t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (a : SmoothAtlas S.X.toSchPseudofunctor)
    (c : RelativeConeEmbeddingChart p) :
    let normalSmallData := normalSmall F hF hStk site hDM S hS _smoothS _finiteS p _finiteX _pOver _relativeDM A charts _joint a
    let dc := (chartCoefficients hS a c).choose_spec.choose
    let O := site.structureSheafAsSmall.{0,1,1}
    let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hDM
    let K := (DmStackDualComplex F hF hStk site hDM v (derivedSheafMonoidalClosedData O)).obj
      (op (A.cotangentObject hDM hS))
    let Krep : CochainComplex (SheafOfModules.{1} (ringCatSheaf O)) ℤ :=
      (DerivedCategory.Q (C := SheafOfModules.{1} (ringCatSheaf O))).objPreimage K
    let trunc := (goodTruncationArrow _).obj Krep
    let t := (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj trunc
    let J := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    letI : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
    let P := abelianQuotientStack J t.left t.right t.hom
    let e := cotangentBigFlatSiteEquivalence F
    let n := normalSmallData.2.2.1.functor ⋙
      totalStackComparison (e.functor.op.toPseudofunctor.comp P) ⋙ coGrothendieckPrecomp e.functor P
    ∀ φ : (conormalTranslationQuotient dc).X.toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{1,0} normalSmallData.2.1 c.toSource,
      ChartForwardData F hF hStk site hDM hS p A a c dc Krep normalSmallData.2.1 φ n →
      ChartForwardPicard F hF hStk site hDM S hS _smoothS _finiteS p _finiteX _pOver _relativeDM
        A charts _joint a c (φ ≫ TauCeti.Stack.twoFiberProduct.fst.{1,0} normalSmallData.2.1 c.toSource) := by
  refine fun φ hdata => ⟨fun shared hn hp hc hd hq ha he => ?_⟩
  obtain ⟨tAlg, tAtlas, normal', projection', action', cotangent', conormalQC',
    differential', cotangentModel', quotient', ground', baseOver', atlas', atlasModel',
    equivalence', quotientAction', equivariant', equivariantEquivalence'⟩ := shared
  cases hn
  cases hp
  refine normalChartPicardTests_of_forwardData F hF hStk site hDM S hS p A a c
    (chartCoefficients hS a c).choose_spec.choose
    (chartCoefficients hS a c).choose_spec.choose_spec.1 _ _ ?_ hc hd hq ha ?_ _ ?_
  · exact φ
  · exact he
  · exact hdata

end HodgeAtoms.Stack.CotangentLocal
