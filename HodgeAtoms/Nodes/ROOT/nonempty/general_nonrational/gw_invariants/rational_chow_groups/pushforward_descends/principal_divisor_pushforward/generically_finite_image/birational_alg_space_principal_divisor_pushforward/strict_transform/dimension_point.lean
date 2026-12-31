module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.stack_points_dimension
import HodgeAtoms.Nodes.«def».chow.stack_points_quasi_sober
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
public import TauCeti.Topology.KrullDimension.Basic
public import Mathlib.Topology.Sober
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open Order
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a separated finite-type Deligne–Mumford stack `X` over a field, an integral closed substack
`D` and a point `x` of `|X|` that is generic in the point-space image of `D`, the dimension of `D`
equals the height of `x` in the specialization order of `|X|`. -/
@[blueprint "birational_alg_space.strict_transform_exists.dimension.point"]
theorem strictTransform_dimension_eq_height {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (D : IntegralClosedSubstack X)
    (x : dmFiniteTypeProperStacks.points X.X) :
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
      dmFiniteTypeProperStacks.pointsTopology X.X
    @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology X.X) x
      (Set.range D.W.pointsMap) →
    D.dimension = (@height _ (specializationPreorder
        (dmFiniteTypeProperStacks.points X.X)) x : WithBot ℕ∞) := by
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points D.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology D.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  intro hD
  letI : Preorder (dmFiniteTypeProperStacks.points X.X) := specializationPreorder _
  have hA : D.dimension = topologicalKrullDim (dmFiniteTypeProperStacks.points D.W.toStack) :=
    (integralClosedSubstack_points_dimension X D).symm
  have hemb : Topology.IsEmbedding D.W.pointsMap := D.W.pointsMap_embedding
  have hB : topologicalKrullDim (dmFiniteTypeProperStacks.points D.W.toStack) =
      topologicalKrullDim (Set.range D.W.pointsMap : Set (dmFiniteTypeProperStacks.points X.X)) :=
    (hemb.toHomeomorph).isHomeomorph.topologicalKrullDim_eq _
  have hdef : closure ({x} : Set (dmFiniteTypeProperStacks.points X.X)) = Set.range D.W.pointsMap :=
    hD.def
  haveI : QuasiSober (dmFiniteTypeProperStacks.points X.X) := stackPoints_quasiSober X hX
  have hC : (height x : WithBot ℕ∞) =
      topologicalKrullDim (closure ({x} : Set (dmFiniteTypeProperStacks.points X.X))) :=
    TauCeti.height_eq_topologicalKrullDim_closure_singleton x
  rw [hA, hB, ← hdef, hC]

end HodgeAtoms.Stack
