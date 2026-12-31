module

public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_etale_object_data

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack

namespace HodgeAtoms

universe u

/-- The map of chart schemes induced by a map of étale objects. -/
def dmEtaleChartMap {Z : StackInGroupoids.{u}}
    {W W' : SchemeChartEtaleObjectData Z.toSchPseudofunctor} (π : W'.object ⟶ W.object) :
    W'.U ⟶ W.U :=
  AlgSpace.ofScheme.preimage (W'.chart.inv ≫ π.φ ≫ W.chart.hom)

end HodgeAtoms
