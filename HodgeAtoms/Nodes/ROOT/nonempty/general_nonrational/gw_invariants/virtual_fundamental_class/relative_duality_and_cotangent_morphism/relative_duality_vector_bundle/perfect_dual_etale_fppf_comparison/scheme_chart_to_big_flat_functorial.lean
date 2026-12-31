module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat_prefunctor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat_composition
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

/-- Evaluation of the scheme-chart arrows in the total category respects identities
and composition. -/
@[blueprint "scheme_chart_to_big_flat_functorial"]
theorem schemeChartToBigFlatFunctorial {S : Scheme.{u}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{u, u + 1}) :
    let q := schemeChartToBigFlatPrefunctor (sliceExtension F)
    (∀ A, q.map (𝟙 A) = 𝟙 (q.obj A)) ∧
      ∀ {A B C} (f : A ⟶ B) (g : B ⟶ C), q.map (f ≫ g) = q.map f ≫ q.map g := by
  constructor
  · intro A
    exact schemeChartToBigFlatIdentity F A
  · intro A B C f g
    exact schemeChartToBigFlatComposition F f g

end HodgeAtoms.Stack
