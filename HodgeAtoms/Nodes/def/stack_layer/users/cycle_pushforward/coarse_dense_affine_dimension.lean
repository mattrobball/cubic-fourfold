module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.coarse_space_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Subcategory

@[expose] public section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- For a stack over `Spec k` with `k` a field, the topological Krull dimension of the selected
dense affine open of the coarse space of an integral closed substack equals the dimension of the
substack. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension"]
theorem coarseDenseAffineDimension {k : Type u} [Field k]
    (X : StackOver (Spec (CommRingCat.of k))) (W : IntegralClosedSubstack X) :
    topologicalKrullDim (selectedCoarseDenseAffineOpen X W).2.2.1 = W.dimension := by
  rw [selectedCoarseDenseAffineOpen_dimension_eq_points, selectedCoarseSpace_dimension]

end HodgeAtoms.Stack
