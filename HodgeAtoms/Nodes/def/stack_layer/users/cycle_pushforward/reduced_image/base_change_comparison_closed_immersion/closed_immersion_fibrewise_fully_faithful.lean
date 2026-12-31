module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_presheaf_mono
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.represented_mono_fibrewise_fully_faithful

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A closed immersion of stacks induces fully faithful functors on scheme fibres. -/
@[blueprint "reduced_image.base_change_comparison_closed_immersion.comparison_factorization.closed_immersion_fibrewise_fully_faithful"]
public theorem isClosedImmersion_fibrewise_fullyFaithful
    {V Y : StackInGroupoids.{u}} (i : StackInGroupoids.Hom V Y)
    (hi : IsClosedImmersion i) (S : Scheme.{u}) :
    (i.app ⟨Opposite.op S⟩).toFunctor.Faithful ∧
      (i.app ⟨Opposite.op S⟩).toFunctor.Full := by
  unfold IsClosedImmersion at hi
  rcases hi with ⟨_, _, hRep⟩
  have hRepMono : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) Y),
      ∃ R : SpaceRep i t, Mono R.toBase := by
    intro T t
    obtain ⟨R, hR⟩ := hRep T t
    exact ⟨R, closedImmersionPresheaf_mono R.toBase hR⟩
  exact representedMono_fibrewise_fullyFaithful i hRepMono S

end HodgeAtoms.Stack
