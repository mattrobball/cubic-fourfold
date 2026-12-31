module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.coarse_points_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.stack_points_dimension
public import Mathlib.Topology.KrullDimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- For a stack over a separated, quasi-compact, locally Noetherian scheme `S` and an integral
closed substack `W`, the topological Krull dimension of the point space of the selected coarse
moduli space of `W` equals the dimension of `W`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.coarse_space_dimension"]
theorem selectedCoarseSpace_dimension {S : Scheme.{u}} [S.IsSeparated] [CompactSpace S]
    [IsLocallyNoetherian S] (X : StackOver S) (W : IntegralClosedSubstack X) :
    topologicalKrullDim (Points (selectedCoarseDenseAffineOpen X W).1.left.obj) = W.dimension := by
  let _inst : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  calc
    topologicalKrullDim (Points (selectedCoarseDenseAffineOpen X W).1.left.obj) =
        topologicalKrullDim (dmFiniteTypeProperStacks.points W.W.toStack) :=
      selectedCoarseSpace_dimension_eq_stackPoints X W
    _ = W.dimension := integralClosedSubstack_points_dimension X W

end HodgeAtoms.Stack
