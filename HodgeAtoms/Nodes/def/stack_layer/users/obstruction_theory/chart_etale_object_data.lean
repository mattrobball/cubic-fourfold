module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

/-!
# Scheme objects of the small étale site with a chosen chart

New-layer restatement (all schemes of a universe `u`, no base) of the old
`SchemeChartEtaleObjectData` (stated there over `Spec ℂ` at universe 0).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A scheme object of the small étale site `X_et` with its scheme chart stored as data: an
object `object` of `X_et`, a scheme `U`, and an isomorphism `chart` of algebraic spaces between
the algebraic space of `object` and the algebraic space of `U`. -/
@[blueprint "def.stack_layer.users.obstruction_theory.chart_etale_object_data"]
structure SchemeChartEtaleObjectData (X : SchPseudofunctor.{u}) where
  /-- The object of the small étale site. -/
  object : AlgebraicSpaceEtaleObject X
  /-- The chart scheme. -/
  U : Scheme.{u}
  /-- The algebraic space of `object` is the algebraic space of `U`. -/
  chart : object.V ≅ AlgSpace.ofScheme.obj U

end HodgeAtoms.Stack
