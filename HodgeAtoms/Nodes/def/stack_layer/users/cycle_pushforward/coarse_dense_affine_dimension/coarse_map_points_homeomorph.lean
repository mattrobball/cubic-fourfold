module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.coarse_map_points_bijective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.coarse_map_points_closed

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The map on point spaces of a coarse moduli space over a locally noetherian scheme is a
homeomorphism. -/
@[blueprint "coarse_map_points_homeomorph_over_base"]
theorem coarseMap_pointsHomeomorph_overBase {B : Scheme.{u}} [IsLocallyNoetherian B]
    (Y : StackOver B)
    (hDM : IsDeligneMumford Y.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack Y)
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (M : AlgSpace.{u}) (π : StackInGroupoids.Hom Y.X (ofAlgSpace M))
    (hCoarse : coarseModuliSpaceDMStack Y hDM hSep hFT M π) :
    ∃ e : @Homeomorph (dmFiniteTypeProperStacks.points Y.X)
        (dmFiniteTypeProperStacks.points (ofAlgSpace M))
        (dmFiniteTypeProperStacks.pointsTopology Y.X)
        (dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace M)),
      ∀ a : StackFieldPoint Y.X.toSchPseudofunctor,
        e (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
          (Quot.mk _ ⟨a.S, a.isSpecOfField,
            (π.app ⟨op a.S⟩).toFunctor.obj a.x⟩ :
            StackPoints (ofAlgSpace M)) := by
  classical
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (ofAlgSpace M)) :=
    dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace M)
  let f := Classical.choose (stackPoints_map_continuous π)
  have hf := Classical.choose_spec (stackPoints_map_continuous π)
  have hBijective := coarseMap_pointsBijective_overBase Y hDM hSep hFT M π hCoarse
  have hClosed := coarseMap_pointsClosed_overBase Y hDM hSep hFT M π hCoarse
  let e := Equiv.toHomeomorphOfContinuousClosed (Equiv.ofBijective f hBijective) hf.1 hClosed
  refine ⟨e, ?_⟩
  intro a
  change f (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) = _
  exact hf.2 a

end HodgeAtoms.Stack
