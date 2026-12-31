module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.closed_inclusion_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

@[expose] public section

open CategoryTheory Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Step of `closedSubstack_inclusionOver_isProper`: universal closedness of the closed substack
inclusion. For every scheme `T` and `t : h_T ⟶ X`, the 2-fibre product `Z ×_X h_T` is represented
by a closed subscheme of `T`, so the point map is a closed embedding, in particular a closed map. -/
@[blueprint "generically_finite_image.closed_substack_inclusion_closed"]
theorem closedSubstack_inclusionOver_closed {B : Scheme.{u}} {X : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (Z : ClosedSubstack X.X)
    (hZ : IsDeligneMumford (Z.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z.toStackOver X) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (Z.toStackOver X)) :
    ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X.X),
      @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology _)
        (dmFiniteTypeProperStacks.pointsTopology _)
        (Classical.choose (points_map_continuous
          (X := twoFibreProductStack (Z.inclusionOver X).left t)
          (Y := schemeStack T)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (Z.inclusionOver X).left t))) := by
  intro T t
  let ι : StackInGroupoids.Hom Z.toStack X.X := (Z.inclusionOver X).left
  have hι : IsClosedImmersion ι := by
    change IsClosedImmersion
      (X := Z.toStack) (Y := X.X) (Z.inclusionOver X).left
    exact Z.isClosedImmersion
  obtain ⟨U, j, ψ, e, hj, hmap⟩ := closedInclusion_fibFactor ι hι T t
  have hjClosed := AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding j
  have hc : IsClosedMap (e ∘ j ∘ ψ.symm) :=
    e.isClosedMap.comp (hjClosed.isClosedMap.comp ψ.symm.isClosedMap)
  exact hmap ▸ hc

end HodgeAtoms.Stack
