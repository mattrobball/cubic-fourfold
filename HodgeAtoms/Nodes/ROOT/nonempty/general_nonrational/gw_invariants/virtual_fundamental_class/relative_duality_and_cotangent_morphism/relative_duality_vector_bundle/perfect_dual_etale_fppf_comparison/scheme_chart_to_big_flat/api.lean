module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "SchemeCharts(" X ")" =>
  InducedCategory (AlgebraicSpaceEtaleObject X) (fun A : SchemeChartEtaleObjectData X => A.object)

set_option backward.isDefEq.respectTransparency false in
/-- The presheaf represented by the projected big-site object is naturally
isomorphic to the underlying presheaf of the stored chart. -/
theorem schemeChartToBigFlat_projection {S : Scheme.{u}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{u, u + 1}) :
    ∃ e : ∀ A : SchemeCharts(sliceExtension F),
        yoneda.obj ((schemeChartToBigFlat F ⋙ totalProj F).obj A) ≅ A.object.V.obj,
      ∀ {A B : SchemeCharts(sliceExtension F)} (f : A ⟶ B),
        yoneda.map ((schemeChartToBigFlat F ⋙ totalProj F).map f) ≫ (e B).hom =
          (e A).hom ≫ f.hom.φ.hom := by
  let G := schemeChartToBigFlat F ⋙ totalProj F
  let q := schemeChartToBigFlatPrefunctor (sliceExtension F)
  let c (A : SchemeCharts(sliceExtension F)) : G.obj A ≅ A.U :=
    (sliceExtensionTotalComparisonProjection F).app (q.obj A)
  let d (A : SchemeCharts(sliceExtension F)) : A.object.V.obj ≅ yoneda.obj A.U :=
    (ObjectProperty.ι _).mapIso A.chart
  refine ⟨fun A => yoneda.mapIso (c A) ≪≫ (d A).symm, ?_⟩
  intro A B f
  let k := AlgSpace.ofScheme.preimage (A.chart.inv ≫ f.hom.φ ≫ B.chart.hom)
  have hc : G.map f ≫ (c B).hom = (c A).hom ≫ k :=
    (sliceExtensionTotalComparisonProjection F).hom.naturality (q.map f)
  have hd : AlgSpace.ofScheme.map k ≫ B.chart.inv = A.chart.inv ≫ f.hom.φ := by
    rw [show AlgSpace.ofScheme.map k = _ from AlgSpace.ofScheme.map_preimage
      (A.chart.inv ≫ f.hom.φ ≫ B.chart.hom)]
    simp
  have hk : yoneda.map k ≫ (d B).inv = (d A).inv ≫ f.hom.φ.hom := by
    rw [← AlgSpace.ofScheme_map_hom]
    exact congrArg (fun r : AlgSpace.ofScheme.obj A.U ⟶ B.object.V => r.hom) hd
  change yoneda.map (G.map f) ≫ yoneda.map (c B).hom ≫ (d B).inv =
    (yoneda.map (c A).hom ≫ (d A).inv) ≫ f.hom.φ.hom
  rw [← Category.assoc, ← yoneda.map_comp, hc, yoneda.map_comp, Category.assoc, hk,
    Category.assoc]

end HodgeAtoms.Stack
