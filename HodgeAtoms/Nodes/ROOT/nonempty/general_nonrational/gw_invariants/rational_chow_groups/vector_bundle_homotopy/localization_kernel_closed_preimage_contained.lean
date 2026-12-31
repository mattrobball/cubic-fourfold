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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Step of the localization kernel: a basis cycle with no inverse-image component over the
open complement has its carrier contained in the closed substack. -/
@[blueprint "localization_kernel_closed_preimage_contained"]
theorem chowLocalizationKernelClosedPreimageContained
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
    V.1.W ≤ Z₀ := by
  apply ClosedSubstack.le_iff.mpr
  intro T x hx
  refine IntegralClosedSubstack.map_mem_of_fieldPoints (Y := X.X) V.1 (V.1.W.inclusionOver X).left Z₀
    (fun a => ?_) T ⟨x, hx⟩
  have hmem : Z₀.objects.prop ⟨op a.S⟩ a.x.obj := by
    by_contra h
    obtain ⟨u, hu⟩ := ClosedSubstack.openComplement_fieldPoint X Z₀
      ⟨a.S, a.isSpecOfField, a.x.obj⟩ h
    have hv : V.1.W.objects.prop ⟨op a.S⟩
        (((Z₀.openComplement X).2.left.app ⟨op a.S⟩).toFunctor.obj u) :=
      hu.symm ▸ a.x.property
    obtain ⟨W, hW, _⟩ := exists_inverseImageComponent_of_fieldPoint hU
      (Z₀.openComplement X).2 V.1 ⟨a.S, a.isSpecOfField, u⟩ hv
    exact hV W hW
  exact hmem

end HodgeAtoms.Stack
