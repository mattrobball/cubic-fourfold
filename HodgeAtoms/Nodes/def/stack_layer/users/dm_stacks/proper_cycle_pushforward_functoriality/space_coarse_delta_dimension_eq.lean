module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ProperPushforwardCyclesInDimension
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.JacobsonDeltaDimension
import StacksFrontier.AlgebraicGeometry.Intersection.MovingLemma.KeyLemma
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.stack_points_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range

/-!
# The delta-dimension of a subspace whose point set is that of a substack

Step of
`def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_coarse_image_dimension`:
over a Jacobson base whose dimension function vanishes at closed points, the delta-dimension
of an integral closed subspace is the topological Krull dimension of its point space
(Stacks 0EDW), which here is carried by the homeomorphism to the point space of `V`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

attribute [local instance] Stacks.AlgebraicGeometry.Space.pointTopology

namespace HodgeAtoms.Stack

universe u

/-- Let `V` be an integral closed substack, `eY` a homeomorphism of its ambient stack
point space with the point space of a good algebraic space `Y'` over a Jacobson dimension
situation `D` whose dimension function vanishes at closed points, and `Z` an integral
closed subspace of `Y'` whose point set is the closure of the image of `|V|`. Then
`Z` has nonnegative delta-dimension, and its delta-dimension read in `WithBot ℕ∞`
is the dimension of `V`. -/
@[blueprint "def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_coarse_delta_dimension_eq"]
theorem spaceCoarseDeltaDimensionEq {K : Type u} [Field K]
    {Y : StackOver (Spec (CommRingCat.of K))} (V : IntegralClosedSubstack Y)
    (D : Stacks.AlgebraicGeometry.Space.BaseSpaceDimensionSituation.{u})
    {Y' : (Stacks.AlgebraicGeometry.BigFppfOver D.site D.base D.base_mem)ᵒᵖ ⥤ Type u}
    (sY' : Y' ⟶ D.space) (hY' : D.IsGood sY')
    (eY : @Homeomorph _ _ (dmFiniteTypeProperStacks.pointsTopology Y.X)
      (Stacks.AlgebraicGeometry.Space.pointTopology D.site D.base D.base_mem Y'))
    (hJac : Stacks.AlgebraicGeometry.Space.HasEtaleLocalProperty D.site D.base D.base_mem D.space
      (fun T : Scheme.{u} => JacobsonSpace T))
    (hδ0 : ∀ b : Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem D.space,
      IsClosed ({b} : Set (Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem D.space)) →
        D.delta b = 0)
    (Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace D.site D.base D.base_mem Y')
    (hZ : Stacks.AlgebraicGeometry.Space.subspacePointSet D.site D.base D.base_mem Y' Z.subspace =
      closure (⇑eY '' Set.range
        (HodgeAtoms.Stack.stackPointsMap (V.W.inclusionOver Y).left))) :
    0 ≤ Stacks.AlgebraicGeometry.Space.deltaDimension D sY' Z ∧
      (((Stacks.AlgebraicGeometry.Space.deltaDimension D sY' Z).toNat : ℕ∞) : WithBot ℕ∞) =
        V.dimension := by
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y.toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V.W.toStack
  obtain ⟨hδnn, hδkrull⟩ :=
    Stacks.AlgebraicGeometry.Space.topologicalKrullDim_points_eq_deltaDimension D sY' hY' hJac
      (fun b hb => hδ0 b hb) Z
  have hembZ : Topology.IsEmbedding
      (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem Z.subspace.toFunctor
        Z.subspace.ι) :=
    (Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.isClosedEmbedding_pointsMap
      D.site D.base D.base_mem hY'.1 Z).isEmbedding
  have hkrullZ : topologicalKrullDim
        (Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem Z.subspace.toFunctor) =
      topologicalKrullDim ↥(Stacks.AlgebraicGeometry.Space.subspacePointSet D.site D.base
        D.base_mem Y' Z.subspace) :=
    IsHomeomorph.topologicalKrullDim_eq _ hembZ.toHomeomorph.isHomeomorph
  have hclosedrange : IsClosed (Set.range
      (HodgeAtoms.Stack.stackPointsMap (V.W.inclusionOver Y).left)) := by
    rw [ClosedSubstack.stackPointsMap_inclusionOver]
    exact ClosedSubstack.pointsMap_isClosed_range V.W
  have hembV : Topology.IsEmbedding V.W.pointsMap :=
    ClosedSubstack.pointsMap_embedding V.W
  have hkrullVset : topologicalKrullDim ↥(closure (⇑eY '' Set.range
        (HodgeAtoms.Stack.stackPointsMap (V.W.inclusionOver Y).left))) =
      V.dimension := by
    calc topologicalKrullDim ↥(closure (⇑eY '' Set.range
            (HodgeAtoms.Stack.stackPointsMap (V.W.inclusionOver Y).left)))
        = topologicalKrullDim ↥(⇑eY '' closure (Set.range
            (HodgeAtoms.Stack.stackPointsMap (V.W.inclusionOver Y).left))) := by
          rw [Homeomorph.image_closure]
      _ = topologicalKrullDim ↥(closure (Set.range
            (HodgeAtoms.Stack.stackPointsMap (V.W.inclusionOver Y).left))) :=
          Stacks.AlgebraicGeometry.topologicalKrullDim_image_eq_of_isEmbedding
            eY.isHomeomorph.isEmbedding _
      _ = topologicalKrullDim ↥(Set.range
            (HodgeAtoms.Stack.stackPointsMap (V.W.inclusionOver Y).left)) := by
          rw [hclosedrange.closure_eq]
      _ = topologicalKrullDim ↥(Set.range V.W.pointsMap) := by
          rw [ClosedSubstack.stackPointsMap_inclusionOver]
          rfl
      _ = topologicalKrullDim ↥(Set.univ : Set
            (dmFiniteTypeProperStacks.points V.W.toStack)) := by
          have h := Stacks.AlgebraicGeometry.topologicalKrullDim_image_eq_of_isEmbedding
            hembV Set.univ
          rwa [Set.image_univ] at h
      _ = topologicalKrullDim (dmFiniteTypeProperStacks.points V.W.toStack) :=
          IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ _).isHomeomorph
      _ = V.dimension := integralClosedSubstack_points_dimension Y V
  exact ⟨hδnn, by rw [← hδkrull, hkrullZ, hZ]; exact hkrullVset⟩

end HodgeAtoms.Stack
