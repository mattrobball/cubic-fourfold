module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.stable_degree_property
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

universe u

namespace HodgeAtoms.Stack

/-- The fixed-degree stable-map property for a smooth projective complex variety,
using the same sealed predicate as the homological-degree realization. -/
abbrev degreeStableMapProperty (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    (markedMapSlicePseudofunctor Y.structureMap n).ObjectProperty :=
  markedStableMapDegreeObjectProperty Y.structureMap n β






end HodgeAtoms.Stack
