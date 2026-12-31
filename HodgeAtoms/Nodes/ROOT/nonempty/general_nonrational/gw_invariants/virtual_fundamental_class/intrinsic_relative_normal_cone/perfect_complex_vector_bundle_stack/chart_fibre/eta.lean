module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_property
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_of_fibred_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.chart_point_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.total_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.lifts
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle

/-!
# The strong transformation for the chart fibre product

`chartFibreProduct_eta0`: for arbitrary `A` (a `Cat.{1, 2}`-valued pseudofunctor on the
universe-lifted total category of `F`) with groupoid fibres, applied to the comparison data
of the extended slice map, there is a strong transformation from the object-and-hom
universe lift of the slice pseudofunctor `QW` to the double precomposition `B₂`, whose
components are equivalences of categories.

Built from `chartFibreProduct_totalEquivalence` (an equivalence of total categories over the
base) and `chartFibreProduct_universalLift` (the universe lift of a total category), via
`strongTrans_of_fibredFunctor`; component equivalences via
`strongTrans_app_isEquiv_of_coGrothendieck_map_isEquiv`.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option linter.style.haveILetI false in
/-- The strong transformation from the universe-lifted slice pseudofunctor to the
double-precomposition, for arbitrary `A` with groupoid fibres. -/
theorem chartFibreProduct_eta0
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (P' : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hP'grp : ∀ U : (Over S)ᵒᵖ, IsGroupoid (P'.obj ⟨U⟩))
    (hP'stk : P'.IsStack (Scheme.fppfTopology.over S))
    (πP' : P' ⟶ F)
    (A : Pseudofunctor
      (LocallyDiscrete (AsSmall.{1} (Pseudofunctor.CoGrothendieck F))ᵒᵖ) Cat.{1, 2})
    (e' : P'.CoGrothendieck ≌ A.CoGrothendieck)
    (he' : e'.functor ⋙ ((Pseudofunctor.CoGrothendieck.forget A ⋙ AsSmall.down) ⋙
        Pseudofunctor.CoGrothendieck.forget F) = Pseudofunctor.CoGrothendieck.forget P')
    (eπ : Pseudofunctor.CoGrothendieck.map πP' ≅
      e'.functor ⋙ (Pseudofunctor.CoGrothendieck.forget A ⋙ AsSmall.down))
    (hπcond : ∀ x : P'.CoGrothendieck,
      (Pseudofunctor.CoGrothendieck.forget F).map (eπ.hom.app x) ≫
        (eqToIso (show (e'.functor ⋙
            (Pseudofunctor.CoGrothendieck.forget A ⋙ AsSmall.down)) ⋙
            Pseudofunctor.CoGrothendieck.forget F =
          Pseudofunctor.CoGrothendieck.forget P' from he')).hom.app x = 𝟙 x.base)
    {W : Scheme.{0}}
    (wW : StackInGroupoids.Hom (schemeStack W) (StackOver.ofSlice F hF hStk).X)
    (cW : W ⟶ S) (yW : F.obj ⟨op (Over.mk cW)⟩)
    (hyW : Nonempty ((wW.app ⟨op W⟩).toFunctor.obj ⟨⟨𝟙 W⟩⟩ ≅
      (inclFibre (F := F) W cW).obj yW))
    (hz : IsTerminal (⟨W, ⟨⟨𝟙 W⟩⟩⟩ :
      (schemeStack W).toSchPseudofunctor.CoGrothendieck))
    (hA : ∀ U : (AsSmall.{1} (Pseudofunctor.CoGrothendieck F))ᵒᵖ,
        IsGroupoid (A.obj ⟨U⟩)) :
    let q := (StackOver.ofSliceMap hP'grp hF hP'stk hStk πP').left
    let X : StackOver W := ⟨twoFibreProductStack q wW,
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} q wW⟩
    let QW := X.sliceProperty.fullsubcategory
    let YW := AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck)
    let θ := chartPointFunctor F cW yW
    let B₁ := (Over.forget YW).op.toPseudofunctor.comp A
    let B₂ := θ.op.toPseudofunctor.comp B₁
    ∃ η : (QW.comp catObjectULift.{2, 0, 1}).comp catULift.{1, 0, 2} ⟶ B₂,
      ∀ t : Over W, (η.app ⟨op t⟩).toFunctor.IsEquivalence := by
  let q : StackInGroupoids.Hom
      (StackOver.ofSlice P' hP'grp hP'stk).X
      (StackOver.ofSlice F hF hStk).X :=
    (StackOver.ofSliceMap hP'grp hF hP'stk hStk πP').left
  let X : StackOver W := ⟨twoFibreProductStack q wW,
    TauCeti.Stack.twoFiberProduct.snd.{1, 0} q wW⟩
  let QW := X.sliceProperty.fullsubcategory
  let YW := AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck)
  let θ := chartPointFunctor F cW yW
  let B₁ := (Over.forget YW).op.toPseudofunctor.comp A
  let B₂ := θ.op.toPseudofunctor.comp B₁
  obtain ⟨H, hH, ⟨isoH⟩⟩ :=
    chartFibreProduct_totalEquivalence F hF hStk P' hP'grp hP'stk πP' A e' he' eπ hπcond
      wW cW yW hyW hz
  obtain ⟨Hup, hHup, ⟨isoUp⟩⟩ := chartFibreProduct_universalLift QW
  haveI hH' := hH
  haveI hHup' := hHup
  haveI hInv : Hup.asEquivalence.inverse.IsEquivalence :=
    CategoryTheory.Equivalence.isEquivalence_inverse _
  let f := Hup.asEquivalence.inverse ⋙ H
  haveI hf : f.IsEquivalence :=
    @Functor.isEquivalence_trans _ _ _ _ _ _ Hup.asEquivalence.inverse H hInv hH'
  let pB₂ := Pseudofunctor.CoGrothendieck.forget B₂
  let pU := Pseudofunctor.CoGrothendieck.forget
    ((QW.comp catObjectULift.{2, 0, 1}).comp catULift.{1, 0, 2})
  let pQW := Pseudofunctor.CoGrothendieck.forget QW
  have isoUnit : 𝟭
      ((QW.comp catObjectULift.{2, 0, 1}).comp catULift.{1, 0, 2}).CoGrothendieck ≅
      Hup.asEquivalence.inverse ⋙ Hup := Hup.asEquivalence.counitIso.symm
  have hw : pU ≅ Hup.asEquivalence.inverse ⋙ pQW :=
    (Functor.leftUnitor pU).symm ≪≫
      Functor.isoWhiskerRight isoUnit pU ≪≫
      Functor.associator Hup.asEquivalence.inverse Hup pU ≪≫
      Functor.isoWhiskerLeft Hup.asEquivalence.inverse isoUp
  have over : f ⋙ pB₂ ≅ pU :=
    Functor.associator Hup.asEquivalence.inverse H pB₂ ≪≫
      Functor.isoWhiskerLeft Hup.asEquivalence.inverse isoH ≪≫
      hw.symm
  have hB₂ : ∀ U : (Over W)ᵒᵖ, IsGroupoid (B₂.obj ⟨U⟩) := fun U => hA _
  obtain ⟨α, e, -⟩ := HodgeAtoms.strongTrans_of_fibredFunctor hB₂ f over
  haveI hMap : (Pseudofunctor.CoGrothendieck.map α).IsEquivalence :=
    CategoryTheory.Functor.isEquivalence_of_iso e.symm
  exact ⟨α, fun t =>
    strongTrans_app_isEquiv_of_coGrothendieck_map_isEquiv hB₂ α hMap t⟩

end HodgeAtoms.Stack
