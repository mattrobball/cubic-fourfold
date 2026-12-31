module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.coarse_map_point_homeomorphism.points_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.coarse_map_point_homeomorphism.points_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.coarse_map_point_homeomorphism.alg_space_points_agreement

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The map on points of a coarse moduli space is a homeomorphism. -/
@[blueprint "coarse_map_point_homeomorphism"]
theorem coarseMap_pointsHomeomorph {K : Type u} [Field K]
    {Z : StackOver (Spec (CommRingCat.of K))}
    (hZ : IsDeligneMumford Z.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (π : StackOver.Hom Z (StackOver.ofAlgSpace M))
    (hCoarse : coarseModuliSpaceDMStack Z hZ.1 hZ.2.1 hZ.2.2 M.left π.left) :
    ∃ e : @Homeomorph (dmFiniteTypeProperStacks.points Z.X) (Points M.left.obj)
        (dmFiniteTypeProperStacks.pointsTopology Z.X) inferInstance,
      ∀ a : StackFieldPoint Z.X.toSchPseudofunctor,
        e (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
          (Points.mk ⟨a.S, a.isSpecOfField,
            pt M.left.obj ((π.left.app ⟨op a.S⟩).toFunctor.obj a.x)⟩ : Points M.left.obj) := by
  classical
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Z.toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology Z.toOver.left
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M).toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology (StackOver.ofAlgSpace M).toOver.left
  let f := Classical.choose (stackPoints_map_continuous π.left)
  have hf := Classical.choose_spec (stackPoints_map_continuous π.left)
  have hBijective : Function.Bijective f := coarseMap_pointsBijective hZ M π hCoarse
  have hClosed := coarseMap_pointsClosed hZ M π hCoarse
  let eStack := Equiv.toHomeomorphOfContinuousClosed
    (Equiv.ofBijective f hBijective) hf.1 hClosed
  obtain ⟨q, hq⟩ := coarseMap_algSpacePointsAgreement M
  refine ⟨eStack.trans q.symm, ?_⟩
  intro a
  change q.symm (f (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩)) = _
  have ha := hf.2 a
  have hqa := hq ⟨a.S, a.isSpecOfField,
    ((π.left.app ⟨op a.S⟩).toFunctor.obj a.x)⟩
  dsimp [f]
  rw [ha]
  exact hqa

end HodgeAtoms.Stack
