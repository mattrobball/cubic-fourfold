module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_immersion_composition_on_stacks.closed_immersion_composition_space_representation
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_immersion_composition_on_stacks.closed_immersion_composite_projection_closed

/-!
# Composites of closed immersions of stacks

New-layer restatement (stacks in groupoids over all schemes of a universe `u`, no base) of the
old `closedImmersionCompositionOnStacks` (stated there over `Spec ℂ` for the old test-scheme
notion `RepresentableClosedImmersion`; nothing in it uses the complex numbers). The closed
immersions of stacks are those of `def.chow.stack_closed_immersion`, the notion the new layer's
closed substacks use.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The composite of two closed immersions of stacks in groupoids is a closed immersion. -/
@[blueprint "def.stack_layer.users.normal_cone.closed_immersion_composition_on_stacks"]
theorem closedImmersionCompositionOnStacks {A B D : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom A B) (j : StackInGroupoids.Hom B D)
    (hi : IsClosedImmersion i) (hj : IsClosedImmersion j) :
    IsClosedImmersion (Pseudofunctor.StrongTrans.vcomp i j) := by
  refine ⟨hi.1, hj.2.1, ?_⟩
  intro T t
  obtain ⟨R⟩ := closedImmersionCompositionSpaceRepExists i j hi hj T t
  exact ⟨R, closedImmersionCompositeProjectionClosed i j hi hj T t R⟩

end HodgeAtoms.Stack
