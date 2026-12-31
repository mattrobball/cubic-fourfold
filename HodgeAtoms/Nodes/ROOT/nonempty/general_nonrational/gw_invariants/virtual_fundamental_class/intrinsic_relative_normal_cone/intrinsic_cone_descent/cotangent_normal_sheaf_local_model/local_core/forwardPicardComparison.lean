module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartForwardPicard
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardChartData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardPicardOfData

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

/-- The truncation functor is independent of the proofs of existence of kernels and cokernels. -/
@[defeq] theorem goodTruncationArrow_abelian_instances {C : Type*} [Category* C] [Abelian C]
      (k : HasKernels C) (c : HasCokernels C) :
      @goodTruncationArrow C _ _ k c =
      @goodTruncationArrow C _ _ Abelian.has_kernels Abelian.has_cokernels := rfl

/-- The comparison with truncation after applying an exact functor is independent of all four proofs. -/
@[defeq] theorem goodTruncationArrowMapIso_abelian_instances {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
      (k : HasKernels C) (c : HasCokernels C) (k' : HasKernels D) (c' : HasCokernels D)
      (W : C ⥤ D) [W.PreservesZeroMorphisms] [PreservesFiniteLimits W]
      [PreservesFiniteColimits W] (K : CochainComplex C ℤ) :
      @goodTruncationArrowMapIso C D _ _ _ _ k c k' c' W _ _ _ K =
      @goodTruncationArrowMapIso C D _ _ _ _ Abelian.has_kernels Abelian.has_cokernels
        Abelian.has_kernels Abelian.has_cokernels W _ _ _ K := rfl

attribute [local instance] HasDerivedCategory.standard

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- With the flat complex and total equivalence fixed, the normalized chart
data give the Picard comparison for every additive quotient pushforward. -/
theorem normalChartPicardTests_of_forwardData {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite _ F (fun T => hF (op T)))
    [locEt : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf
      (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)))]
    [locFl : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf
      (site.structureSheafAsSmall.{0, 1, 1})))]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (S : StackOver Base) (hS : IsAlgebraicStack S.X)
    (p : StackInGroupoids.Hom (StackOver.ofSlice F hF hStk).X S.X)
    (A : RelativeDmCotangentPresentation p) (a : SmoothAtlas S.X.toSchPseudofunctor)
    (chart : RelativeConeEmbeddingChart p) {H : QuasicoherentSheaf chart.U}
    (d : @Scheme.Hom.conormal _ _ chart.i
      (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion) ⟶ H)
    (hH : Scheme.Modules.isFiniteLocallyFree chart.U H.obj)
    (Krep : CochainComplex (SheafOfModules.{1} (ringCatSheaf
      (site.structureSheafAsSmall.{0, 1, 1}))) ℤ)
    (shared : CotangentNormalSheafCharts p (StackOver.ofSlice F hF hStk).toBase)
    (φ : StackInGroupoids.Hom (conormalTranslationQuotient d).X
      (twoFibreProductStack shared.projection chart.toSource))
    (hc : shared.cotangent chart = H) (hd : HEq (shared.differential chart) d.hom)
    (hq : shared.quotient chart = conormalTranslationQuotient d)
    (ha : HEq (shared.atlas chart) (conormalTranslationQuotient_chartAtlas d hH).choose)
    (he : HEq ((shared.equivariant chart).φ ≫
        TauCeti.Stack.twoFiberProduct.fst.{1,0} shared.projection chart.toSource)
      (φ ≫ TauCeti.Stack.twoFiberProduct.fst.{1,0} shared.projection chart.toSource)) :
    let O := site.structureSheafAsSmall.{0,1,1}
    let trunc := (goodTruncationArrow _).obj Krep
    letI : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
    let J := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    let W := SheafOfModules.toSheaf (ringCatSheaf O)
    let t := W.mapArrow.obj trunc
    let Q := abelianQuotientStack J t.left t.right t.hom
    let e := cotangentBigFlatSiteEquivalence F
    let P := e.functor.op.toPseudofunctor.comp Q
    let Fbig := (F.comp (catULift.{1})).comp (catObjectULift.{2})
    ∀ m : shared.normal.toSchPseudofunctor.CoGrothendieck ≌
      (totalStack (X := Fbig) P).CoGrothendieck,
      ChartForwardData F hF hStk site hDM hS p A a chart d Krep shared.projection φ
        (m.functor ⋙ totalStackComparison P ⋙ coGrothendieckPrecomp e.functor Q) →
      NormalChartPicardTests F hF hStk site S hS p a hDM A shared Krep m chart := by
  refine fun m hdata => ⟨fun m' hm => ?_⟩
  cases hm
  have key := @realizesConeChartPicardComparison_of_data Base F hF hStk site locEt locFl hDM S.X
    hS p A a chart H d hH Krep shared φ hc hd hq ha he
  have useKey := fun n hd0 g g' dmap hg hg' => key n g g' dmap hg hg' hd0
  have fin := useKey _ hdata
  have assoc {C₁ : Type _} {C₂ : Type _} {C₃ : Type _} {C₄ : Type _} {C₅ : Type _}
      [Category.{_} C₁] [Category.{_} C₂] [Category.{_} C₃] [Category.{_} C₄] [Category.{_} C₅]
      {f : C₁ ⥤ C₂} {i : C₂ ⥤ C₃} {j : C₃ ⥤ C₄} {k : C₄ ⥤ C₅}
      (P : (C₁ ⥤ C₅) → Prop) (h : P ((f ⋙ i ⋙ j) ⋙ k)) :
      P ((f ⋙ i) ⋙ j ⋙ k) := h
  have rearranged := fun g g' dmap hg hg' =>
    assoc (RealizesConeChartPicardComparison hS F hF hStk site p hDM a A shared chart Krep dmap)
      (fin g g' dmap hg hg')
  dsimp +instances only [goodTruncationArrow_abelian_instances,
    goodTruncationArrowMapIso_abelian_instances] at rearranged ⊢
  exact rearranged

end HodgeAtoms.Stack.CotangentLocal
