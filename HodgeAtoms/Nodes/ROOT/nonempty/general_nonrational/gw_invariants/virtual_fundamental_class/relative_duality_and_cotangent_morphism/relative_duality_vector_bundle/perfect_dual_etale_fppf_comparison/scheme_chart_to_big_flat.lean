module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat_functorial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "SchemeCharts(" X ")" =>
  InducedCategory (AlgebraicSpaceEtaleObject X) (fun A : SchemeChartEtaleObjectData X => A.object)

attribute [local irreducible] sliceExtension in
set_option maxHeartbeats 1000000 in
/-- The functor from the scheme objects of the small étale site to the big fppf
site, evaluating each scheme chart at its identity section. -/
@[blueprint "scheme_chart_to_big_flat"]
def schemeChartToBigFlat {S : Scheme.{u}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{u, u + 1}) :
    SchemeCharts(sliceExtension F) ⥤ Pseudofunctor.CoGrothendieck F :=
  let G := sliceExtension F
  let q := schemeChartToBigFlatPrefunctor G
  let eval : SchemeCharts(G) ⥤ Pseudofunctor.CoGrothendieck G :=
    { obj := q.obj
      map := q.map
      map_id := (schemeChartToBigFlatFunctorial F).1
      map_comp := (schemeChartToBigFlatFunctorial F).2 }
  eval ⋙ sliceExtensionTotalComparison F

end HodgeAtoms.Stack
