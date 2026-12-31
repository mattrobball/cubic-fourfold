module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_section_models.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_differential_exists.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_section_natural.api

public noncomputable section
open Opposite CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack AlgebraicTopology.Singular HodgeAtoms.Nodes.Concepts
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- The comparison between the small étale and scheme section cotangents is natural in the section diagram. -/
theorem Stack.schemeSectionChartModel_exists : Nonempty schemeSectionChartModel := by
  obtain ⟨M⟩ := schemeEtaleDifferentialModel_exists
  exact schemeSectionChartModel_of_differential M

end HodgeAtoms
