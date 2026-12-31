module

public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map
import all HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack

namespace HodgeAtoms

universe u

/-- The map of chart schemes is the preimage of the étale arrow transported along the
stored chart isomorphisms under the fully faithful scheme embedding. -/
theorem dmEtaleChartMap_def {Z : StackInGroupoids.{u}}
    {W W' : SchemeChartEtaleObjectData Z.toSchPseudofunctor} (π : W'.object ⟶ W.object) :
    dmEtaleChartMap π = AlgSpace.ofScheme.preimage (W'.chart.inv ≫ π.φ ≫ W.chart.hom) := by
  rfl

end HodgeAtoms
