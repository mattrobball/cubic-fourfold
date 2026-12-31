module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat_prefunctor
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat_prefunctor

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "SchemeCharts(" X ")" =>
  InducedCategory (AlgebraicSpaceEtaleObject X) (fun A : SchemeChartEtaleObjectData X => A.object)

set_option backward.isDefEq.respectTransparency false in
/-- The schemes underlying the chart prefunctor represent the chart spaces,
compatibly with the underlying algebraic-space maps of chart arrows. -/
theorem schemeChartToBigFlatPrefunctor_charts
    (F : Pseudofunctor (LocallyDiscrete Schemeᵒᵖ) Cat.{u, u + 1}) :
    let q := schemeChartToBigFlatPrefunctor F
    ∃ d : ∀ A : SchemeCharts(F), A.object.V ≅ AlgSpace.ofScheme.obj (q.obj A).base,
      ∀ {A B : SchemeCharts(F)} (f : A ⟶ B),
        (d A).hom ≫ AlgSpace.ofScheme.map (q.map f).base = f.hom.φ ≫ (d B).hom := by
  refine ⟨fun A => A.chart, ?_⟩
  intro A B f
  let k := AlgSpace.ofScheme.preimage (A.chart.inv ≫ f.hom.φ ≫ B.chart.hom)
  have hk : AlgSpace.ofScheme.map k = A.chart.inv ≫ f.hom.φ ≫ B.chart.hom :=
    AlgSpace.ofScheme.map_preimage _
  have h : A.chart.hom ≫ AlgSpace.ofScheme.map k = f.hom.φ ≫ B.chart.hom := by
    rw [hk, Iso.hom_inv_id_assoc]
  exact h

end HodgeAtoms.Stack
