module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Whiskering
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.chart_point_functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.point_n_equiv

/-!
# The isomorphism `v₀` of total functors at the chart point

For a pseudofunctor `F` of groupoids over `S`, a stack map `wW : schemeStack W ⟶ ofSlice F`,
a chart point `yW` of `F` over `cW : W ⟶ S`, the total functor of `wW` followed by the
slice-extension comparison is naturally isomorphic to the composite of the slice total
equivalence with the chart-point functor and the universe-lifting comparison `AsSmall.down`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

set_option linter.style.haveILetI false in
/-- The total functor `M wW ⋙ C F` is naturally isomorphic to
`D ⋙ θ ⋙ Over.forget YW ⋙ AsSmall.down`. -/
theorem chartFibreProduct_v0
    {S W : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (wW : StackInGroupoids.Hom (schemeStack W) (StackOver.ofSlice F hF hStk).X)
    (cW : W ⟶ S) (yW : F.obj ⟨op (Over.mk cW)⟩)
    (hyW : Nonempty ((wW.app ⟨op W⟩).toFunctor.obj ⟨⟨𝟙 W⟩⟩ ≅
      (inclFibre (F := F) W cW).obj yW))
    (hz : IsTerminal (⟨W, ⟨⟨𝟙 W⟩⟩⟩ : (schemeStack W).toSchPseudofunctor.CoGrothendieck)) :
    Nonempty ((Pseudofunctor.CoGrothendieck.map wW ⋙ sliceExtensionTotalComparison F) ≅
      (((Over.equivalenceOfIsTerminal hz).inverse ⋙
          Over.post (X := (⟨W, ⟨⟨𝟙 W⟩⟩⟩ :
            (schemeStack W).toSchPseudofunctor.CoGrothendieck))
            (Pseudofunctor.CoGrothendieck.forget
              (schemeStack W).toSchPseudofunctor)) ⋙
        (chartPointFunctor F cW yW ⋙
          Over.forget (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck)))) ⋙
        AsSmall.down) := by
  obtain ⟨hyW⟩ := hyW
  let z : (schemeStack W).toSchPseudofunctor.CoGrothendieck := ⟨W, ⟨⟨𝟙 W⟩⟩⟩
  let y : F.CoGrothendieck := ⟨Over.mk cW, yW⟩
  let YW : AsSmall.{1} F.CoGrothendieck := AsSmall.up.obj y
  let D : (schemeStack W).toSchPseudofunctor.CoGrothendieck ⥤ Over W :=
    (Over.equivalenceOfIsTerminal hz).inverse ⋙
      Over.post (X := z) (Pseudofunctor.CoGrothendieck.forget
        (schemeStack W).toSchPseudofunctor)
  let Fmap : (schemeStack W).toSchPseudofunctor.CoGrothendieck ⥤ F.CoGrothendieck :=
    Pseudofunctor.CoGrothendieck.map wW ⋙ sliceExtensionTotalComparison F
  let i : Fmap.obj z ≅ y :=
    (sliceExtensionTotalComparison F).mapIso
      ((Pseudofunctor.CoGrothendieck.ι (sliceExtension F) W).mapIso hyW)
  let L : (schemeStack W).toSchPseudofunctor.CoGrothendieck ⥤ Over y :=
    { obj := fun x => Over.mk (Fmap.map (hz.from x) ≫ i.hom)
      map := fun {x x'} m => Over.homMk (Fmap.map m) (by
        have hterm : m ≫ hz.from x' = hz.from x := hz.hom_ext _ _
        simp only [Over.mk_hom]
        rw [← Category.assoc, ← Functor.map_comp, hterm])
      map_id := fun x => by
        apply Over.OverMorphism.ext
        change Fmap.map (𝟙 x) = 𝟙 (Fmap.obj x)
        exact Fmap.map_id x
      map_comp := fun {x x' x''} m n => by
        apply Over.OverMorphism.ext
        simp only [Over.comp_left, Over.homMk_left, Functor.map_comp] }
  let N : Over y ⥤ Over W :=
    Over.post (X := y) (Pseudofunctor.CoGrothendieck.forget F) ⋙
      (Over.mk cW).iteratedSliceForward
  haveI hN : N.IsEquivalence :=
    chartPoint_overPost_iteratedSlice_isEquivalence F hF cW yW
  let B : Over W ⥤ Over y :=
    { obj := fun t => Over.mk (chartPointPullbackMap F cW yW t)
      map := fun {t t'} s => Over.homMk (chartPointHomLift F cW yW s)
        (chartPointHomLift_comp F cW yW s)
      map_id := fun t => by
        apply Over.OverMorphism.ext
        exact chartPointHomLift_id F cW yW t
      map_comp := fun {t t' t''} s s' => by
        apply Over.OverMorphism.ext
        exact chartPointHomLift_comp_hom F cW yW s s' }
  have eB : B ⋙ N ≅ 𝟭 (Over W) := by
    refine NatIso.ofComponents (fun t => ?_) ?_
    · change (B ⋙ N).obj (Over.mk t.hom) ≅ Over.mk t.hom
      exact Iso.refl _
    · intro t t' s
      apply Over.OverMorphism.ext
      change ((B ⋙ N).map s).left ≫ 𝟙 t'.left = 𝟙 t.left ≫ Over.Hom.left s
      have hmaps : ((B ⋙ N).map s).left = Over.Hom.left s := by
        dsimp only [B, N, Functor.comp_map]
        simp only [Over.post_map, Over.iteratedSliceForward_map, Over.homMk_left,
          Pseudofunctor.CoGrothendieck.forget_map, chartPointHomLift_base, chartOverHomMap]
      rw [hmaps]
      calc Over.Hom.left s ≫ 𝟙 t'.left
          = Over.Hom.left s := Category.comp_id (Over.Hom.left s)
        _ = 𝟙 t.left ≫ Over.Hom.left s := (Category.id_comp (Over.Hom.left s)).symm
  have eL : L ⋙ N ≅ D := by
    let α := sliceExtensionTotalComparisonProjection F
    let comp : ∀ x : (schemeStack W).toSchPseudofunctor.CoGrothendieck,
        (L ⋙ N).obj x ≅ D.obj x := fun x => by
      let A : (sliceExtension F).CoGrothendieck :=
        (Pseudofunctor.CoGrothendieck.map wW).obj x
      let Bz : (sliceExtension F).CoGrothendieck :=
        (Pseudofunctor.CoGrothendieck.map wW).obj z
      let h : A ⟶ Bz :=
        (Pseudofunctor.CoGrothendieck.map wW).map (hz.from x)
      let g : Bz ⟶ (Pseudofunctor.CoGrothendieck.ι (sliceExtension F) W).obj
          ((inclFibre (F := F) W cW).obj yW) :=
        (Pseudofunctor.CoGrothendieck.ι (sliceExtension F) W).map hyW.hom
      have hgbase : g.base = 𝟙 W :=
        CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_base
          (sliceExtension F) W hyW.hom
      have htarget : (α.hom.app
          ((Pseudofunctor.CoGrothendieck.ι (sliceExtension F) W).obj
            ((inclFibre (F := F) W cW).obj yW))) = 𝟙 W := by
        change eqToHom (rfl : W = W) = 𝟙 W
        rw [eqToHom_refl]
      have hnatG := α.hom.naturality g
      have hiBase : (i.hom).base.left = α.hom.app Bz := by
        have hcomp : i.hom = (sliceExtensionTotalComparison F).map g := by
          rfl
        rw [hcomp]
        have hnatG' : (totalProj F).map ((sliceExtensionTotalComparison F).map g) ≫
            α.hom.app ((Pseudofunctor.CoGrothendieck.ι (sliceExtension F) W).obj
              ((inclFibre (F := F) W cW).obj yW)) =
            α.hom.app Bz ≫ g.base := hnatG
        rw [htarget, hgbase] at hnatG'
        have h1 : (totalProj F).map ((sliceExtensionTotalComparison F).map g) =
            (totalProj F).map ((sliceExtensionTotalComparison F).map g) ≫ 𝟙 W :=
          (Category.comp_id _).symm
        have h3 : α.hom.app Bz ≫ 𝟙 W = α.hom.app Bz := Category.comp_id _
        exact h1.trans (hnatG'.trans h3)
      refine Over.isoMk (α.app A) ?_
      have hnatH := α.hom.naturality h
      have hnatH' : (totalProj F).map ((sliceExtensionTotalComparison F).map h) ≫
          α.hom.app Bz = α.hom.app A ≫ h.base := hnatH
      have hmbase : h.base = (hz.from x).base := rfl
      rw [hmbase] at hnatH'
      change α.hom.app A ≫ (hz.from x).base =
        ((Fmap.map (hz.from x) ≫ i.hom).base).left
      rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, Over.comp_left, hiBase]
      change α.hom.app A ≫ (hz.from x).base =
        (totalProj F).map ((sliceExtensionTotalComparison F).map h) ≫ α.hom.app Bz
      exact hnatH'.symm
    refine NatIso.ofComponents comp ?_
    intro x x' m
    have hnatM := α.hom.naturality
      ((Pseudofunctor.CoGrothendieck.map wW).map m)
    have hnatM' : (totalProj F).map ((sliceExtensionTotalComparison F).map
        ((Pseudofunctor.CoGrothendieck.map wW).map m)) ≫
      α.hom.app ((Pseudofunctor.CoGrothendieck.map wW).obj x') =
      α.hom.app ((Pseudofunctor.CoGrothendieck.map wW).obj x) ≫
      ((Pseudofunctor.CoGrothendieck.map wW).map m).base := hnatM
    apply Over.OverMorphism.ext
    simp only [Over.comp_left]
    change (totalProj F).map ((sliceExtensionTotalComparison F).map
        ((Pseudofunctor.CoGrothendieck.map wW).map m)) ≫
      α.hom.app ((Pseudofunctor.CoGrothendieck.map wW).obj x') =
      α.hom.app ((Pseudofunctor.CoGrothendieck.map wW).obj x) ≫ m.base
    exact hnatM'
  have hLDB : Nonempty (L ≅ D ⋙ B) := by
    let compIso : L ⋙ N ≅ (D ⋙ B) ⋙ N :=
      eL ≪≫ ((Functor.rightUnitor D).symm ≪≫
        Functor.isoWhiskerLeft D eB.symm ≪≫
        (Functor.associator D B N).symm)
    exact ⟨Functor.fullyFaithfulCancelRight N compIso⟩
  obtain ⟨eLDB⟩ := hLDB
  have hv0 : (L ⋙ Over.forget y) ≅ ((D ⋙ B) ⋙ Over.forget y) :=
    Functor.isoWhiskerRight eLDB (Over.forget y)
  have hSrc : Pseudofunctor.CoGrothendieck.map wW ⋙ sliceExtensionTotalComparison F =
      L ⋙ Over.forget y := rfl
  have hObj : ∀ t : Over W,
      (B ⋙ Over.forget y).obj t =
        ((chartPointFunctor F cW yW ⋙ Over.forget YW) ⋙ AsSmall.down).obj t := by
    intro t
    dsimp only [B]
    simp only [Functor.comp_obj]
    rfl
  have hMap : ∀ (t t' : Over W) (s : t ⟶ t'),
      HEq ((B ⋙ Over.forget y).map s)
        (((chartPointFunctor F cW yW ⋙ Over.forget YW) ⋙ AsSmall.down).map s) := by
    intro t t' s
    dsimp only [B]
    simp only [Functor.comp_map, Over.forget_map, Over.homMk_left]
    exact HEq.rfl
  have hBfun : B ⋙ Over.forget y =
      (chartPointFunctor F cW yW ⋙ Over.forget YW) ⋙ AsSmall.down :=
    Functor.hext hObj hMap
  let eTgt : ((D ⋙ B) ⋙ Over.forget y) ≅
      ((D ⋙ (chartPointFunctor F cW yW ⋙ Over.forget YW)) ⋙ AsSmall.down) :=
    Functor.associator D B (Over.forget y) ≪≫
      Functor.isoWhiskerLeft D (eqToIso hBfun) ≪≫
      (Functor.associator D (chartPointFunctor F cW yW ⋙ Over.forget YW)
        AsSmall.down).symm
  exact ⟨eqToIso hSrc ≪≫ hv0 ≪≫ eTgt⟩

end HodgeAtoms.Stack
