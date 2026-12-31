module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child1
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_closed.alg_space_transport_square
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_closed.closed_alg_space_transport_homeomorph
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Closedness of a map on algebraic-space points transports to closedness of the
corresponding map on stack points: if `q : A ⟶ h_T` induces a closed map `Points.map q`,
then the stack-points map of `A` viewed as a stack to the scheme stack `h_T` is closed. -/
@[blueprint "closed_alg_space_transport"]
theorem closedAlgSpaceTransport {T : Scheme.{u}} (A : AlgSpace.{u})
    (q : A.obj ⟶ yoneda.obj T) (hq : IsClosedMap (Points.map q)) :
    @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace A))
      (dmFiniteTypeProperStacks.pointsTopology (schemeStack T))
      (stackPointsMap (X := ofAlgSpace A) (Y := schemeStack T)
        (ofPresheafHom q : StackInGroupoids.Hom (ofAlgSpace A) (schemeStack T))) := by
  obtain ⟨eA, heA⟩ := points_space_agreement_homeomorph A
  obtain ⟨eT, heT⟩ := points_space_agreement_homeomorph (AlgSpace.ofScheme.obj T)
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (ofAlgSpace A)) :=
    dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace A)
  letI : TopologicalSpace
      (dmFiniteTypeProperStacks.points (ofAlgSpace (AlgSpace.ofScheme.obj T))) :=
    dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace (AlgSpace.ofScheme.obj T))
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack T)) :=
    dmFiniteTypeProperStacks.pointsTopology (schemeStack T)
  have hsymmT : ∀ y, eT.symm y =
      stackToAlgSpacePoint (AlgSpace.ofScheme.obj T) y := by
    intro y
    induction y using Quot.ind with
    | _ a =>
      rw [stackToAlgSpacePoint_mk]
      refine (Homeomorph.symm_apply_eq eT).mpr ?_
      rw [heT]
      rfl
  have hsymmA : ∀ x, eA.symm x = stackToAlgSpacePoint A x := by
    intro x
    induction x using Quot.ind with
    | _ a =>
      rw [stackToAlgSpacePoint_mk]
      refine (Homeomorph.symm_apply_eq eA).mpr ?_
      rw [heA]
      rfl
  have hconj : (eT.symm ∘
        stackPointsMap (X := ofAlgSpace A) (Y := schemeStack T)
          (ofPresheafHom q : StackInGroupoids.Hom (ofAlgSpace A) (schemeStack T)) ∘
        eA) = Points.map q := by
    funext p
    refine Points.ind (fun a => ?_) p
    have hA : stackToAlgSpacePoint A (eA (Points.mk a)) = Points.mk a := by
      rw [← hsymmA]
      exact Homeomorph.symm_apply_apply eA _
    show eT.symm (stackPointsMap (X := ofAlgSpace A) (Y := schemeStack T)
        (ofPresheafHom q : StackInGroupoids.Hom (ofAlgSpace A) (schemeStack T))
        (eA (Points.mk a))) = Points.map q (Points.mk a)
    exact (hsymmT _).trans
      ((stackToAlgSpacePoint_map A q _).symm.trans (congrArg (Points.map q) hA))
  exact HodgeAtoms.isClosedMap_of_homeomorph_transport eA eT _
    (hconj.symm ▸ hq)

end HodgeAtoms.Stack
