module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.chart_frames.cotangent_local_frame
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic

public section

noncomputable section

/-- The chosen cotangent frame on the standard chart `Uⱼ = D₊(xⱼ)`: the isomorphism from the free sheaf on `{i | i ≠ j}` to the restriction of the native Kähler differentials, taken from `cotangentLocalFrame`. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrow.child1"]
def cotangentChartFrame (j : Fin 6) :=
  Classical.choose (cotangentLocalFrame j)

end
