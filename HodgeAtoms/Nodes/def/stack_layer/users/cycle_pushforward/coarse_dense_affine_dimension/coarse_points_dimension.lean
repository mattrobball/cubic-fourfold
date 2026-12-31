module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.KrullDimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.coarse_map_points_homeomorph
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child1
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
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

/-- The coarse moduli map preserves the topological dimension of the point space. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.coarse_points_dimension"]
theorem selectedCoarseSpace_dimension_eq_stackPoints {S : Scheme.{u}} [S.IsSeparated]
    [CompactSpace S] [IsLocallyNoetherian S]
    (X : StackOver S) (W : IntegralClosedSubstack X) :
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology W.W.toStack
    topologicalKrullDim (Points (selectedCoarseDenseAffineOpen X W).1.left.obj) =
      topologicalKrullDim (dmFiniteTypeProperStacks.points W.W.toStack) := by
  classical
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  have hCoarseDim :
      topologicalKrullDim (Points (selectedCoarseDenseAffineOpen X W).1.left.obj) =
        topologicalKrullDim (dmFiniteTypeProperStacks.points W.W.toStack) := by
    let A := selectedCoarseDenseAffineOpen X W
    change topologicalKrullDim (Points A.1.left.obj) =
      topologicalKrullDim (dmFiniteTypeProperStacks.points W.W.toStack)
    rcases A with ⟨M, π, V, j, hDM, hSep, hFT, hCoarse, hV⟩
    letI : TopologicalSpace
        (dmFiniteTypeProperStacks.points (W.W.toStackOver X).X) :=
      dmFiniteTypeProperStacks.pointsTopology (W.W.toStackOver X).X
    obtain ⟨e, _he⟩ := coarseMap_pointsHomeomorph_overBase
      (W.W.toStackOver X) hDM hSep hFT M.left π.left hCoarse
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (ofAlgSpace M.left)) :=
      dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace M.left)
    obtain ⟨eM, _heM⟩ := points_space_agreement_homeomorph M.left
    calc
      topologicalKrullDim (Points M.left.obj) =
          topologicalKrullDim (dmFiniteTypeProperStacks.points (ofAlgSpace M.left)) :=
        IsHomeomorph.topologicalKrullDim_eq eM eM.isHomeomorph
      _ = topologicalKrullDim (dmFiniteTypeProperStacks.points W.W.toStack) :=
        (IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph).symm
  exact hCoarseDim

end HodgeAtoms.Stack
