module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_etale_object_data
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom

/-!
# The small étale site of scheme objects with stored charts

New-layer restatement (over all schemes of a universe `u`, no base) of the old file
`…etale_site_cohomology/scheme_object_site.lean` (stated there for pseudofunctors on schemes over
`Spec ℂ`, at universe 0; nothing in it uses the complex numbers).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The map from the stored scheme chart to `X`: the morphism of stacks `h_U ⟶ h_V` induced by
the inverse of the chart isomorphism `V ≅ U`, followed by the étale map `v : h_V ⟶ X`. -/
@[blueprint "def.stack_layer.users.obstruction_theory.scheme_object_site.toX"]
def SchemeChartEtaleObjectData.toX {X : SchPseudofunctor.{u}} (A : SchemeChartEtaleObjectData X) :
    (schemeStack A.U).toSchPseudofunctor.StrongTrans X :=
  (HodgeAtoms.Stack.ofPresheafHom A.chart.inv.hom).vcomp A.object.v


end HodgeAtoms.Stack
