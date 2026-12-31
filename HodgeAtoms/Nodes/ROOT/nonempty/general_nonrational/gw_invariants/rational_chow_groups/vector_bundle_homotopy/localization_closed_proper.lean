module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_closed_good
import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.closed_inclusion_proper
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Subcategory



@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A closed substack of a separated Deligne–Mumford stack of finite type over a field
is itself a separated Deligne–Mumford stack of finite type, and its inclusion is proper. -/
@[blueprint "localization_closed_proper"]
theorem chowLocalizationClosedProper
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X) :
    ∃ hZ : IsDeligneMumford (Z₀.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.toStackOver X) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.toStackOver X),
      IsProperMorphismDMStacks hZ hX (Z₀.inclusionOver X) := by
  let P : X.X.toSchPseudofunctor.ObjectProperty := Z₀.objects
  let _ : P.IsClosedUnderMapObj := Z₀.isClosedUnderMapObj
  let ι : StackInGroupoids.Hom Z₀.toStack X.X := P.ι
  have hClosed : IsClosedImmersion (X := Z₀.toStack) (Y := X.X) ι :=
    Z₀.isClosedImmersion
  have hFullyFaithful : ∀ b : Scheme.{u}ᵒᵖ, (ι.app ⟨b⟩).toFunctor.FullyFaithful :=
    fun b => ObjectProperty.fullyFaithfulι (P.prop ⟨b⟩)
  have hProjection (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X.X) :
      Topology.IsClosedEmbedding (Classical.choose (points_map_continuous
        (X := twoFibreProductStack ι t) (Y := schemeStack T)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ι t)) :
          StackPoints (twoFibreProductStack ι t) → StackPoints (schemeStack T)) := by
    obtain ⟨U, j, ψ, eT, hj, hFactor⟩ := closedInclusion_fibFactor ι hClosed T t
    rw [hFactor]
    exact eT.isClosedEmbedding.comp (hj.isClosedEmbedding.comp ψ.symm.isClosedEmbedding)
  refine ⟨chowLocalizationClosedGood X Z₀ hX, ?_, ?_, ?_, ?_⟩
  · intro T t V _ hVCompact
    exact (hProjection T t).isProperMap.isCompact_preimage hVCompact
  · intro T t A
    exact closedInclusion_smoothAtlas_lft ι hClosed T t A
  · exact closedInclusion_relativeDiag_proper ι hFullyFaithful
  · intro T t
    exact (hProjection T t).isClosedMap

end HodgeAtoms.Stack
