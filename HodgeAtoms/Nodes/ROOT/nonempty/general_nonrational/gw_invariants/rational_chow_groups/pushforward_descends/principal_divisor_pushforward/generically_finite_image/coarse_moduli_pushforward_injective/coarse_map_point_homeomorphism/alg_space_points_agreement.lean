module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Field.Defs
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child1

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

@[blueprint "coarse_map_point_homeomorphism_alg_space_points_agreement"]
theorem coarseMap_algSpacePointsAgreement {K : Type u} [Field K]
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K)))) :
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M).toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology (StackOver.ofAlgSpace M).toOver.left
    ∃ q : @Homeomorph (Points M.left.obj)
        (dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M).toOver.left)
        inferInstance
        (dmFiniteTypeProperStacks.pointsTopology (StackOver.ofAlgSpace M).toOver.left),
      ∀ a : StackFieldPoint (StackOver.ofAlgSpace M).toOver.left.toSchPseudofunctor,
        q.symm (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
          (Points.mk ⟨a.S, a.isSpecOfField, pt M.left.obj a.x⟩ : Points M.left.obj) := by
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (ofAlgSpace M.left)) :=
    dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace M.left)
  obtain ⟨e, he⟩ := points_space_agreement_homeomorph M.left
  refine ⟨e, fun a => ?_⟩
  rcases a with ⟨S, hS, ⟨⟨x⟩⟩⟩
  exact e.symm_apply_eq.mpr (he ⟨S, hS, x⟩).symm

end HodgeAtoms.Stack
