module
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import all HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

theorem ClosedSubstack.pointsMap_surjective_of_objects_top
    {Y : StackInGroupoids.{u}} (V : ClosedSubstack Y)
    (hV : V.objects.prop = ⊤) : Function.Surjective V.pointsMap := by
  classical
  intro y
  refine Quot.inductionOn y ?_
  intro a
  refine ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨a.x, ?_⟩⟩, ?_⟩
  · rw [hV]
    trivial
  · rfl

/-- The stack morphism including a closed substack induces its closed-substack point map. -/
theorem ClosedSubstack.stackPointsMap_inclusionOver {B : Scheme.{u}} (X : StackOver B)
    (V : ClosedSubstack X.X) :
    stackPointsMap (ClosedSubstack.inclusionOver X V).left = V.pointsMap := by
  funext p
  induction p using Quot.ind with
  | _ a =>
    obtain ⟨S, hS, x⟩ := a
    rw [stackPointsMap_mk]
    rfl

/-- The point map of a closed substack forgets membership on field-valued representatives. -/
theorem ClosedSubstack.pointsMap_mk {Y : StackInGroupoids.{u}} (V : ClosedSubstack Y)
    (S : Scheme.{u}) (hS : IsSpecOfField S)
    (x : V.toStack.toSchPseudofunctor.obj (.mk (op S))) :
    V.pointsMap (Quot.mk _ ⟨S, hS, x⟩) = Quot.mk _ ⟨S, hS, x.obj⟩ := by
  rfl

end HodgeAtoms.Stack
