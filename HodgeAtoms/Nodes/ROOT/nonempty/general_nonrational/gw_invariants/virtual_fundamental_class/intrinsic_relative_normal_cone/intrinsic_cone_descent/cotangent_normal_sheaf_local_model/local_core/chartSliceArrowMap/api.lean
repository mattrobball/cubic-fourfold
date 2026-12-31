module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceArrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardChangeArrow
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat_prefunctor
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map ι)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false in
/-- The geometric chart functor sends the arrow of étale charts to the arrow of flat slices. -/
theorem chartSliceArrow_map {Base : Scheme.{0}}
    (F : LocallyDiscrete (Over Base)ᵒᵖ ⥤ᵖ Cat.{0,1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩)) (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    {S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom (StackOver.ofSlice F hF hStk).X S}
    (u v : RelativeConeEmbeddingChart p) (h : v.U ⟶ u.U)
    (cell : (show (schemeStack v.U).toSchPseudofunctor ⟶
      (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor from v.toSource) ≅ schemeStackMap h ≫ u.toSource)
    (b : (map (schemeStackMap h)).obj
        (⟨v.U, ⟨⟨𝟙 v.U⟩⟩⟩ : (schemeStack v.U).toSchPseudofunctor.CoGrothendieck) ⟶
      (⟨u.U, ⟨⟨𝟙 u.U⟩⟩⟩ : (schemeStack u.U).toSchPseudofunctor.CoGrothendieck)) :
    let A := normalSheafChartEtaleObject v
    let B := normalSheafChartEtaleObject u
    let a : EtaleSiteHom A.object B.object := ⟨AlgSpace.ofScheme.map h, cell⟩
    (schemeChartToBigFlat F ⋙ AsSmall.up.{0,1,1}).map (X := A) (Y := B)
      (InducedCategory.homMk a) =
      chartSliceArrow F hF hStk u.toSource v.toSource h cell b := by
  intro A B a
  refine Eq.trans ?_ (chartSliceArrow_eq F hF hStk u.toSource v.toSource h cell b).symm
  let c := (cell.hom.as.app ⟨op v.U⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 v.U)))
  let t := (map u.toSource).map b
  let f : (show InducedCategory _ (fun C : SchemeChartEtaleObjectData (sliceExtension F) => C.object) from A) ⟶ B :=
    InducedCategory.homMk a
  apply (sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}).congr_map
  change (schemeChartToBigFlatPrefunctor (sliceExtension F)).map f =
    (ι (sliceExtension F) v.U).map c ≫ t
  let wu := (map u.toSource).obj (⟨u.U, ⟨⟨𝟙 u.U⟩⟩⟩ : (schemeStack u.U).toSchPseudofunctor.CoGrothendieck)
  let wv := (map v.toSource).obj (⟨v.U, ⟨⟨𝟙 v.U⟩⟩⟩ : (schemeStack v.U).toSchPseudofunctor.CoGrothendieck)
  let wv' := (map u.toSource).obj ((map (schemeStackMap h)).obj
    (⟨v.U, ⟨⟨𝟙 v.U⟩⟩⟩ : (schemeStack v.U).toSchPseudofunctor.CoGrothendieck))
  have hi := @Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_comp_eq _ _ (sliceExtension F) v.U wv.fiber wv'.fiber c wu t
  rw [hi]
  let k := AlgSpace.ofScheme.preimage (A.chart.inv ≫ a.φ ≫ B.chart.hom)
  have hk : k = t.base := by
    have hb : b.base = h := (toUniversalPoint_base _ b).trans (Category.id_comp h)
    change k = b.base
    rw [hb]
    apply AlgSpace.ofScheme.map_injective
    rw [show AlgSpace.ofScheme.map k = _ from AlgSpace.ofScheme.map_preimage _]
    change 𝟙 _ ≫ AlgSpace.ofScheme.map h ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.comp_id]

  let x := ((map (schemeStackMap h)).obj
    (⟨v.U, ⟨⟨𝟙 v.U⟩⟩⟩ : (schemeStack v.U).toSchPseudofunctor.CoGrothendieck)).fiber
  let y := (⟨u.U, ⟨⟨𝟙 u.U⟩⟩⟩ : (schemeStack u.U).toSchPseudofunctor.CoGrothendieck).fiber
  have hf (j : v.U ⟶ u.U) (hj : j = b.base)
      (d : x ⟶ ((schemeStack u.U).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj y) :
      (⟨j, c ≫ (u.toSource.app ⟨op v.U⟩).toFunctor.map d ≫
          (u.toSource.naturality j.op.toLoc).hom.toNatTrans.app y⟩ : wv ⟶ wu) =
        (⟨t.base,c ≫ t.fiber⟩ : wv ⟶ wu) := by
    subst j
    have hd : d = b.fiber := Discrete.hom_eq
    rw [hd]
    rfl
  dsimp only [schemeChartToBigFlatPrefunctor]
  have ha : (EtaleSiteHom.α f.hom (op A.U) (A.chart.inv.hom.app (op A.U) (𝟙 A.U))).hom = c := by
    change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp f.hom.iso ⟨op A.U⟩)).hom.app
      (ULift.up (Discrete.mk (A.chart.inv.hom.app (op A.U) (𝟙 A.U)))) = c
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  rw [ha]
  change k = b.base at hk
  let hd : x ⟶ ((schemeStack u.U).toSchPseudofunctor.map k.op.toLoc).toFunctor.obj y := by
    refine ⟨?_⟩
    rw [hk]
    exact b.fiber.eq
  exact hf k hk hd
end HodgeAtoms.Stack.CotangentLocal
