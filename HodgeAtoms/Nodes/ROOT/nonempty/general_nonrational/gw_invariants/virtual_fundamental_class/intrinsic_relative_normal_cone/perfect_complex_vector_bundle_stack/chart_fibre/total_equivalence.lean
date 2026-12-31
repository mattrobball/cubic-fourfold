module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Whiskering
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_property
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.chart_point_functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.categorical_pullback_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.precomp_twice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.total_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.point_v
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.point_j_equiv
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_property.exists_slice_property_total_equivalence
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.affine_module_torsor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

/-!
# Total-category comparison for the chart fibre product

Two pieces of the comparison between the total category of the slice pseudofunctor `QW` of the
2-fibre product and the total category of the double precomposition `B₂`:

* `chartFibreProduct_u`: the isomorphism `M q ⋙ (C F ⋙ AsSmall.up) ≅ a ⋙ p A` obtained from
  the slice-map comparison and a chart-point equivalence `e'`.
* `chartFibreProduct_totalEquivalence`: an equivalence of total categories over the base,
  chained from the slice-property total equivalence `R`, the total 2-fibre-product comparison,
  transport along `a`, `D`, `J`, and the inverse of the double-precomposition comparison.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The comparison `u` identifies the total functor of the extended slice map with the
chart-point equivalence, after universe lifting. -/
theorem chartFibreProduct_u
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
    (eπ : Pseudofunctor.CoGrothendieck.map πP' ≅
      e'.functor ⋙ (Pseudofunctor.CoGrothendieck.forget A ⋙ AsSmall.down)) :
    Nonempty
      (Pseudofunctor.CoGrothendieck.map
          (StackOver.ofSliceMap hP'grp hF hP'stk hStk πP').left ⋙
          (sliceExtensionTotalComparison F ⋙ AsSmall.up.{0, 1, 1}) ≅
        (sliceExtensionTotalComparison P' ⋙ e'.functor) ⋙
          Pseudofunctor.CoGrothendieck.forget A) := by
  let q : StackInGroupoids.Hom
      (StackOver.ofSlice P' hP'grp hP'stk).X
      (StackOver.ofSlice F hF hStk).X :=
    (StackOver.ofSliceMap hP'grp hF hP'stk hStk πP').left
  obtain ⟨ecomp, -⟩ := StackOver.ofSliceMap_comparison hP'grp hF hP'stk hStk πP'
  let up : Pseudofunctor.CoGrothendieck F ⥤
      AsSmall.{1} (Pseudofunctor.CoGrothendieck F) := AsSmall.up.{0, 1, 1}
  let cow : (Pseudofunctor.CoGrothendieck.forget A ⋙ AsSmall.down) ⋙ up ≅
      Pseudofunctor.CoGrothendieck.forget A :=
    (Functor.associator (Pseudofunctor.CoGrothendieck.forget A) AsSmall.down up) ≪≫
      Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.forget A)
        (AsSmall.equiv (C := Pseudofunctor.CoGrothendieck F)).counitIso ≪≫
      Functor.rightUnitor (Pseudofunctor.CoGrothendieck.forget A)
  refine ⟨?_⟩
  calc
    Pseudofunctor.CoGrothendieck.map q ⋙ (sliceExtensionTotalComparison F ⋙ up)
        ≅ (Pseudofunctor.CoGrothendieck.map q ⋙ sliceExtensionTotalComparison F) ⋙ up :=
          (Functor.associator (Pseudofunctor.CoGrothendieck.map q)
            (sliceExtensionTotalComparison F) up).symm
    _ ≅ (sliceExtensionTotalComparison P' ⋙ Pseudofunctor.CoGrothendieck.map πP') ⋙ up :=
          Functor.isoWhiskerRight ecomp up
    _ ≅ sliceExtensionTotalComparison P' ⋙
          (Pseudofunctor.CoGrothendieck.map πP' ⋙ up) :=
          Functor.associator (sliceExtensionTotalComparison P')
            (Pseudofunctor.CoGrothendieck.map πP') up
    _ ≅ sliceExtensionTotalComparison P' ⋙
          ((e'.functor ⋙ (Pseudofunctor.CoGrothendieck.forget A ⋙ AsSmall.down)) ⋙ up) :=
          Functor.isoWhiskerLeft (sliceExtensionTotalComparison P')
            (Functor.isoWhiskerRight eπ up)
    _ ≅ sliceExtensionTotalComparison P' ⋙
          (e'.functor ⋙
            ((Pseudofunctor.CoGrothendieck.forget A ⋙ AsSmall.down) ⋙ up)) :=
          Functor.isoWhiskerLeft (sliceExtensionTotalComparison P')
            (Functor.associator e'.functor
              (Pseudofunctor.CoGrothendieck.forget A ⋙ AsSmall.down) up)
    _ ≅ sliceExtensionTotalComparison P' ⋙
          (e'.functor ⋙ Pseudofunctor.CoGrothendieck.forget A) :=
          Functor.isoWhiskerLeft (sliceExtensionTotalComparison P')
            (Functor.isoWhiskerLeft e'.functor cow)
    _ ≅ (sliceExtensionTotalComparison P' ⋙ e'.functor) ⋙
          Pseudofunctor.CoGrothendieck.forget A :=
          (Functor.associator (sliceExtensionTotalComparison P') e'.functor
            (Pseudofunctor.CoGrothendieck.forget A)).symm

set_option linter.style.haveILetI false in
/-- The total category of the slice pseudofunctor `QW` is equivalent, over the base, to the
total category of the double precomposition `B₂`. -/
theorem chartFibreProduct_totalEquivalence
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
      (schemeStack W).toSchPseudofunctor.CoGrothendieck)) :
    let q := (StackOver.ofSliceMap hP'grp hF hP'stk hStk πP').left
    let X : StackOver W := ⟨twoFibreProductStack q wW,
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} q wW⟩
    let QW := X.sliceProperty.fullsubcategory
    let YW := AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck)
    let θ := chartPointFunctor F cW yW
    let B₁ := (Over.forget YW).op.toPseudofunctor.comp A
    let B₂ := θ.op.toPseudofunctor.comp B₁
    ∃ H : QW.CoGrothendieck ⥤ B₂.CoGrothendieck,
      H.IsEquivalence ∧
        Nonempty (H ⋙ Pseudofunctor.CoGrothendieck.forget B₂ ≅
          Pseudofunctor.CoGrothendieck.forget QW) := by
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
  let z : (schemeStack W).toSchPseudofunctor.CoGrothendieck := ⟨W, ⟨⟨𝟙 W⟩⟩⟩
  let D : (schemeStack W).toSchPseudofunctor.CoGrothendieck ⥤ Over W :=
    (Over.equivalenceOfIsTerminal hz).inverse ⋙
      Over.post (X := z)
        (Pseudofunctor.CoGrothendieck.forget (schemeStack W).toSchPseudofunctor)
  let K := chartPointFunctor F cW yW ⋙ Over.forget YW
  let pA := Pseudofunctor.CoGrothendieck.forget A
  let pB₂ := Pseudofunctor.CoGrothendieck.forget B₂
  let pQW := Pseudofunctor.CoGrothendieck.forget QW
  let πsrc : CategoricalPullback (Pseudofunctor.CoGrothendieck.map q)
        (Pseudofunctor.CoGrothendieck.map wW) ⥤
      (schemeStack W).toSchPseudofunctor.CoGrothendieck :=
    CategoricalPullback.π₂ (Pseudofunctor.CoGrothendieck.map q)
      (Pseudofunctor.CoGrothendieck.map wW)
  let πdst : CategoricalPullback pA K ⥤ Over W :=
    CategoricalPullback.π₂ pA K
  obtain ⟨R, hR, ⟨isoR⟩⟩ := StackOver.exists_sliceProperty_total_equivalence X hz
  obtain ⟨Hsrc, hHsrc, ⟨isoSrc⟩⟩ :
      ∃ Hsrc : X.X.toSchPseudofunctor.CoGrothendieck ⥤
          CategoricalPullback (Pseudofunctor.CoGrothendieck.map q)
            (Pseudofunctor.CoGrothendieck.map wW),
        Hsrc.IsEquivalence ∧
          Nonempty (Hsrc ⋙ CategoricalPullback.π₂
              (Pseudofunctor.CoGrothendieck.map q)
              (Pseudofunctor.CoGrothendieck.map wW) ≅
            Pseudofunctor.CoGrothendieck.map X.toBase) :=
    exists_isEquivalence_categoricalPullback_twoFiberProduct q wW
  have isoRs : (R ⋙ Pseudofunctor.CoGrothendieck.map X.toBase) ⋙ D ≅ pQW := isoR
  have isoSrcs : Hsrc ⋙ πsrc ≅ Pseudofunctor.CoGrothendieck.map X.toBase := isoSrc
  obtain ⟨u⟩ := chartFibreProduct_u F hF hStk P' hP'grp hP'stk πP' A e' eπ
  obtain ⟨v⟩ := chartFibreProduct_v F hF hStk wW cW yW hyW hz
  haveI : (sliceExtensionTotalComparison F ⋙ AsSmall.up.{0, 1, 1}).IsEquivalence :=
    sliceExtensionTotalComparison_comp_AsSmall_up_isEquivalence F
  haveI hD : D.IsEquivalence := by
    haveI h1 : (Over.equivalenceOfIsTerminal hz).inverse.IsEquivalence :=
      CategoryTheory.Equivalence.isEquivalence_inverse _
    haveI h2 : (Over.post (X := z)
        (Pseudofunctor.CoGrothendieck.forget (schemeStack W).toSchPseudofunctor)).IsEquivalence :=
      totalCategory_overPost_isEquivalence (schemeStack W) z
    exact Functor.isEquivalence_trans
      ((Over.equivalenceOfIsTerminal hz).inverse)
      (Over.post (X := z)
        (Pseudofunctor.CoGrothendieck.forget (schemeStack W).toSchPseudofunctor))
  haveI : (sliceExtensionTotalComparison P').IsEquivalence :=
    sliceExtensionTotalComparison_isEquivalence P'
  haveI ha : (sliceExtensionTotalComparison P' ⋙ e'.functor).IsEquivalence :=
    Functor.isEquivalence_trans (sliceExtensionTotalComparison P') e'.functor
  obtain ⟨Htr, hHtr, ⟨isoTr⟩⟩ :
      ∃ Htr : CategoricalPullback (Pseudofunctor.CoGrothendieck.map q)
            (Pseudofunctor.CoGrothendieck.map wW) ⥤
          CategoricalPullback (Pseudofunctor.CoGrothendieck.forget A) K,
        Htr.IsEquivalence ∧
          Nonempty (Htr ⋙ CategoricalPullback.π₂
              (Pseudofunctor.CoGrothendieck.forget A) K ≅
            CategoricalPullback.π₂ (Pseudofunctor.CoGrothendieck.map q)
              (Pseudofunctor.CoGrothendieck.map wW) ⋙ D) :=
    exists_equivalence_categoricalPullback_of_equivalences
      (f := Pseudofunctor.CoGrothendieck.map q)
      (g := Pseudofunctor.CoGrothendieck.map wW)
      (sliceExtensionTotalComparison P' ⋙ e'.functor) D
      (sliceExtensionTotalComparison F ⋙ AsSmall.up.{0, 1, 1})
      pA K u v
  have isoTrs : Htr ⋙ πdst ≅ πsrc ⋙ D := isoTr
  obtain ⟨Hdst, hHdst, ⟨isoDst⟩⟩ :
      ∃ Hdst : B₂.CoGrothendieck ⥤ CategoricalPullback pA K,
        Hdst.IsEquivalence ∧
          Nonempty (Hdst ⋙ CategoricalPullback.π₂ pA K ≅ pB₂) :=
    exists_equivalence_categoricalPullback_precomp_twice θ (Over.forget YW) A
  have isoDsts : Hdst ⋙ πdst ≅ pB₂ := isoDst
  letI hHdstI := hHdst
  let isoDstInv : Hdst.inv ⋙ pB₂ ≅ πdst :=
    ((Functor.leftUnitor πdst).symm ≪≫
      Functor.isoWhiskerRight Hdst.asEquivalence.counitIso.symm πdst ≪≫
      Functor.associator Hdst.inv Hdst πdst ≪≫
      Functor.isoWhiskerLeft Hdst.inv isoDsts).symm
  let H := ((R ⋙ Hsrc) ⋙ Htr) ⋙ Hdst.inv
  haveI hR' := hR
  haveI hHsrc' := hHsrc
  haveI hHtr' := hHtr
  haveI hH : H.IsEquivalence := by
    change (((R ⋙ Hsrc) ⋙ Htr) ⋙ Hdst.inv).IsEquivalence
    haveI h1 : (R ⋙ Hsrc).IsEquivalence :=
      Functor.isEquivalence_trans R Hsrc
    haveI h2 : ((R ⋙ Hsrc) ⋙ Htr).IsEquivalence :=
      Functor.isEquivalence_trans (R ⋙ Hsrc) Htr
    exact Functor.isEquivalence_trans ((R ⋙ Hsrc) ⋙ Htr) Hdst.inv
  refine ⟨H, hH, ?_⟩
  refine ⟨?_⟩
  calc
    H ⋙ pB₂
        ≅ (((R ⋙ Hsrc) ⋙ Htr) ⋙ (Hdst.inv ⋙ pB₂)) :=
          Functor.associator ((R ⋙ Hsrc) ⋙ Htr) Hdst.inv pB₂
    _ ≅ (((R ⋙ Hsrc) ⋙ Htr) ⋙ πdst) :=
          Functor.isoWhiskerLeft ((R ⋙ Hsrc) ⋙ Htr) isoDstInv
    _ ≅ (R ⋙ Hsrc) ⋙ (Htr ⋙ πdst) :=
          Functor.associator (R ⋙ Hsrc) Htr πdst
    _ ≅ (R ⋙ Hsrc) ⋙ (πsrc ⋙ D) :=
          Functor.isoWhiskerLeft (R ⋙ Hsrc) isoTrs
    _ ≅ ((R ⋙ Hsrc) ⋙ πsrc) ⋙ D :=
          (Functor.associator (R ⋙ Hsrc) πsrc D).symm
    _ ≅ (R ⋙ (Hsrc ⋙ πsrc)) ⋙ D :=
          Functor.isoWhiskerRight (Functor.associator R Hsrc πsrc) D
    _ ≅ (R ⋙ Pseudofunctor.CoGrothendieck.map X.toBase) ⋙ D :=
          Functor.isoWhiskerRight
            (Functor.isoWhiskerLeft R isoSrcs) D
    _ ≅ pQW := isoRs

end HodgeAtoms.Stack
