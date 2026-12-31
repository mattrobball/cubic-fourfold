module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.KrullDimension
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.dense_open_dimension_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen.api
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Subcategory

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- For a stack over `Spec k` with `k` a field and an integral closed substack `W`, the
topological Krull dimension of the selected dense affine open `V` of the selected coarse space
`M` of `W` equals the topological Krull dimension of the point space `|M|`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension"]
theorem selectedCoarseDenseAffineOpen_dimension_eq_points {k : Type u} [Field k]
    (X : StackOver (Spec (CommRingCat.of k))) (W : IntegralClosedSubstack X) :
    topologicalKrullDim (selectedCoarseDenseAffineOpen X W).2.2.1 =
      topologicalKrullDim (Points (selectedCoarseDenseAffineOpen X W).1.left.obj) := by
  let A := selectedCoarseDenseAffineOpen X W
  change topologicalKrullDim A.2.2.1 = topologicalKrullDim (Points A.1.left.obj)
  have hFiniteType : dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace A.1) :=
    selectedCoarseDenseAffineOpen_isFiniteTypeStack_fst X W
  have hLocallyOfFiniteType : HoldsViaSome @LocallyOfFiniteType A.1.hom.hom :=
    ((algebraic_space_agreement_finite_type A.1 inferInstance inferInstance).mp hFiniteType).2
  rcases A with ⟨M, π, V, j, hDM, hSep, hFT, hCoarse, ⟨_, hj, hDense⟩⟩
  have hIntegral := integral_coarse_moduli_space X W M.left ⟨hDM, hSep, hFT, π.left, hCoarse⟩
  exact denseOpen_dimension_eq M.hom.hom hLocallyOfFiniteType hIntegral.1 j hj hDense

end HodgeAtoms.Stack
