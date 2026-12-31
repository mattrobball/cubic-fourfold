module

import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- An integral substack meeting an open complement is contained in any closed substack
containing its restriction there. -/
theorem IntegralClosedSubstack.le_of_openComplement {B : Scheme.{u}} {X : StackOver B}
    (L : IntegralClosedSubstack X) (Z F : ClosedSubstack X.X) (hn : ¬ L.W ≤ Z)
    (ho : L.W.inverseImage (Z.openComplement X).2.left ≤
      F.inverseImage (Z.openComplement X).2.left) : L.W ≤ F := by
  classical
  let : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  let : TopologicalSpace (dmFiniteTypeProperStacks.points L.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology L.W.toStack
  have : IrreducibleSpace (dmFiniteTypeProperStacks.points L.W.toStack) := L.irreducible
  let C (A : ClosedSubstack X.X) := L.W.pointsMap ⁻¹' Set.range A.pointsMap
  have hc (A : ClosedSubstack X.X) : IsClosed (C A) :=
    A.pointsMap_isClosed_range.preimage L.W.pointsMap_embedding.continuous
  have hm (A : ClosedSubstack X.X) (a : StackFieldPoint L.W.toStack.toSchPseudofunctor) :
      (Quot.mk _ a : dmFiniteTypeProperStacks.points L.W.toStack) ∈ C A ↔
        A.objects.prop ⟨op a.S⟩ a.x.obj := by
    constructor
    · rintro ⟨p, hp⟩
      induction p using Quot.ind with
      | _ b =>
        exact ClosedSubstack.mem_of_points_eq A ⟨a.S, a.isSpecOfField, a.x.obj⟩
          ⟨b.S, b.isSpecOfField, b.x.obj⟩ hp.symm b.x.property
    · intro h
      exact ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨a.x.obj, h⟩⟩, rfl⟩
  have hall (A : ClosedSubstack X.X) (ha : ∀ p, p ∈ C A) : L.W ≤ A := by
    refine ClosedSubstack.le_iff.mpr fun T x hx => ?_
    exact IntegralClosedSubstack.map_mem_of_fieldPoints L (L.W.inclusionOver X).left A
      (fun a => (hm A a).mp (ha _)) T ⟨x, hx⟩
  have hne : Set.Nonempty (C Z)ᶜ := by
    by_contra h
    exact hn (hall Z fun p => by by_contra hp; exact h ⟨p, hp⟩)
  have hd : Dense (C Z)ᶜ := (hc Z).isOpen_compl.dense hne
  have hsub : (C Z)ᶜ ⊆ C F := by
    intro p
    induction p using Quot.ind with
    | _ a =>
      intro h
      have hnot : ¬ Z.objects.prop ⟨op a.S⟩ a.x.obj := fun hz => h ((hm Z a).mpr hz)
      obtain ⟨y, hy⟩ := ClosedSubstack.openComplement_fieldPoint X Z
        ⟨a.S, a.isSpecOfField, a.x.obj⟩ hnot
      let j := (Z.openComplement X).2.left
      change (j.app ⟨op a.S⟩).toFunctor.obj y = a.x.obj at hy
      have hly : (L.W.inverseImage j).objects.prop ⟨op a.S⟩ y :=
        (ClosedSubstack.mem_inverseImage_iff L.W j _ y).mpr (hy.symm ▸ a.x.property)
      have hfy := (ClosedSubstack.mem_inverseImage_iff F j _ y).mp
        (ClosedSubstack.le_iff.mp ho _ y hly)
      exact (hm F a).mpr (hy ▸ hfy)
  exact hall F fun p => closure_minimal hsub (hc F) (hd p)

end HodgeAtoms.Stack
