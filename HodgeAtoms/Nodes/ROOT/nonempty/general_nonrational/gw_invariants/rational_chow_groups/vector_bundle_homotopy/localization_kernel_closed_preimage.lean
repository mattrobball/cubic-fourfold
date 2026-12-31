module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Topology.AlexandrovDiscrete
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_kernel_closed_preimage_contained
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_kernel_closed_preimage_of_contained

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Step of the localization kernel: a basis cycle with no inverse-image component over the
open complement is the closed-inclusion pushforward of a basis cycle on the closed substack. -/
@[blueprint "localization_kernel_closed_preimage"]
theorem chowLocalizationKernelClosedPreimage
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hZ : IsDeligneMumford (Z₀.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.toStackOver X) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.toStackOver X))
    (hU : IsDeligneMumford (Z₀.openComplement X).1.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.openComplement X).1 ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.openComplement X).1)
    (hi : IsProperMorphismDMStacks hZ hX (Z₀.inclusionOver X))
    (hj : IsFlatMorphismDMStacks (Z₀.openComplement X).2.left)
    (hjdim : IsPureRelativeDimensionDMStacks (Z₀.openComplement X).2.left 0)
    (k : ℤ) (V : {W : IntegralSubstack.IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (hV : ∀ Z : IntegralSubstack.IntegralClosedSubstack (Z₀.openComplement X).1,
      ¬ IsInverseImageComponent (Z₀.openComplement X).2 V.1 Z) :
    ∃ W : {W : IntegralSubstack.IntegralClosedSubstack (Z₀.toStackOver X) //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
      (cyclePushforward hZ hX (Z₀.inclusionOver X) hi k) (Finsupp.single W 1) = Finsupp.single V 1 := by
  have hle : V.1.W ≤ Z₀ :=
    chowLocalizationKernelClosedPreimageContained X Z₀ hX hZ hU hi hj hjdim k V hV
  exact chowLocalizationKernelClosedPreimageOfContained X Z₀ hX hZ hU hi hj hjdim k V hle

end HodgeAtoms.Stack
