module
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_conormal_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceConormal
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceConormal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartNormalizedSquare
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartNormalizedSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceConormalData.api
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

/- The composition cell of represented stacks, written as in the normal-sheaf local model. -/
set_option quotPrecheck false in
local notation "mapComp" =>
  (fun {V W Y : Scheme.{0}} (f : V ⟶ W) (g : W ⟶ Y) =>
    (eqToIso (congrArg (HodgeAtoms.Stack.ofPresheafHom) (CategoryTheory.yoneda.map_comp f g)) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp (CategoryTheory.yoneda.map f) (CategoryTheory.yoneda.map g) :
      (show (schemeStack V).toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor
        from HodgeAtoms.schemeStackMap (f ≫ g)) ≅
        HodgeAtoms.schemeStackMap f ≫ HodgeAtoms.schemeStackMap g))

set_option allowUnsafeReducibility true in
attribute [local reducible] IsNormalizedChartConormalSquare StackOver.ofSlice CategoryTheory.Functor.mapArrow CategoryTheory.Arrow.mk schemeStack AlgSpace.ofScheme CategoryTheory.ObjectProperty.lift CategoryTheory.ObjectProperty.ι CategoryTheory.inducedFunctor
attribute [local instance 1100] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits

attribute [local instance 1200] CategoryTheory.instHasWeakSheafifyOfHasSheafify
set_option allowUnsafeReducibility true in
attribute [local reducible] CategoryTheory.sheafCompose CategoryTheory.Functor.sheafPushforwardContinuous
  CategoryTheory.Functor.whiskeringRight CategoryTheory.Functor.whiskeringLeft CategoryTheory.Functor.comp
set_option allowUnsafeReducibility true in
attribute [local irreducible] SheafOfModules.overMap
  Functor.mapDerivedCategory Sheaf.moduleDirectImage
  derivedTwoTermRestrictionIso derivedSliceModuleRestrictionComp
  cochainDoubleFunctor DerivedCategory.Q
set_option cleanup.letToHave false in
/-- Normalized comparisons on two charts agree after the transposed map of their
dual quotients and restriction to the smaller flat slice. -/
theorem chartSliceConormal_natural_of_normalized {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite _ F (fun T => hF (op T)))
    [locEt : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf
      (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)))]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    (p : StackInGroupoids.Hom (StackOver.ofSlice F hF hStk).X S)
    (A : RelativeDmCotangentPresentation p) (a : SmoothAtlas S.toSchPseudofunctor)
    (u v : RelativeConeEmbeddingChart p)
    (kc : NormalSheafChartChange p mapComp v u)
    {Hu : QuasicoherentSheaf u.U} {Hv : QuasicoherentSheaf v.U}
    (du : @Scheme.Hom.conormal _ _ u.i
      (@IsImmersion.instOfIsClosedImmersion _ _ _ u.isClosedImmersion) ⟶ Hu)
    (dv : @Scheme.Hom.conormal _ _ v.i
      (@IsImmersion.instOfIsClosedImmersion _ _ _ v.isClosedImmersion) ⟶ Hv)
    (hHu : Scheme.Modules.isFiniteLocallyFree u.U Hu.obj)
    (hHv : Scheme.Modules.isFiniteLocallyFree v.U Hv.obj)
    (hdu : IsChartCotangentDifferential hS a u Hu.obj du.hom)
    (hdv : IsChartCotangentDifferential hS a v Hv.obj dv.hom)
    (dG : (Scheme.Modules.pullback kc.ambient.chartMap).obj Hu.obj ⟶ Hv.obj)
    (hG : IsInducedCotangentTransition hS a u.i v.i kc.ambient.chartMap kc.ambient.ambientMap
      u.toTarget v.toTarget u.smooth v.smooth kc.ambient.overTarget kc.ambient.commutingSquare
      Hu.obj Hv.obj dG)
    (hc : IsNormalizedChartConormalSquare F hF hStk site hDM hS p A a u v kc)
    : IsChartSliceConormalNatural F hF hStk site hDM hS p A a u v kc du dv dG := by
  intro comm grp b L
    sameu Oqu Flqu Gu Mu RUu EtUu lsu lu datu
    samev Oqv Flqv Gv Mv RUv EtUv lsv lv datv
    iu iv hnat resF s sM sG
  have hbf := chartSliceArrow_base F hF hStk u.toSource v.toSource kc.ambient.chartMap kc.sourceCell b
  refine chartSliceConormalSquare_intro
    (U := (schemeChartToBigFlat F ⋙ AsSmall.up.{0,1,1}).obj (normalSheafChartEtaleObject u))
    (V := (schemeChartToBigFlat F ⋙ AsSmall.up.{0,1,1}).obj (normalSheafChartEtaleObject v)) ?_
  refine fun datau datav mu mv => ?_
  let _ : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
  have mu := mu.out
  have mv := mv.out
  refine mu.elim fun hgu hemu => hemu.elim fun du' hhu => ?_
  have eqHu := hhu.1
  subst Hu
  have hdqu := eq_of_heq hhu.2.1
  subst du'
  refine hhu.2.2.elim fun mmu hwu => ?_
  refine mv.elim fun hgv hemv => hemv.elim fun dv' hhv => ?_
  have eqHv := hhv.1
  subst Hv
  have hdqv := eq_of_heq hhv.2.1
  subst dv'
  refine hhv.2.2.elim fun mmv hwv => ?_
  with_reducible_and_instances
    have eu₀ := eq_of_heq hwu.2
    have ev₀ := eq_of_heq hwv.2
  subst datau
  subst datav
  refine fun β hβl hβr => ?_
  with_reducible_and_instances
    refine @hc b datu datv ?_ hgu du hdu hgv dv hdv dG hG iu iv hnat s sM sG
      mmu ?_ mmv ?_ β hβl hβr
  · exact hbf
  · have hu := hwu.1
    unfold normalChartFlatConormalComparison at hu ⊢
    with_reducible_and_instances exact hu
  · have hv := hwv.1
    unfold normalChartFlatConormalComparison at hv ⊢
    with_reducible_and_instances exact hv
end HodgeAtoms.Stack.CotangentLocal
