module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.RingTheory.Nagata
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_generator_closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_generator_closure_length
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_generator_normalization_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_generator_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace.api

public noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Generator case of the localization lift: the pushforward of a principal divisor on the
normalization of an integral closed substack of the open complement is the cycle-level flat
pullback of a rational equivalence on `X`. The proof extends `W` to its closure in `X` and
restricts the resulting normalization and rational function back to the open. -/
@[blueprint "localization_exact_lift_generator"]
theorem chowLocalizationRatEquivLiftGenerator
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hU : IsDeligneMumford (Z₀.openComplement X).1.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.openComplement X).1 ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.openComplement X).1)
    (hj : IsFlatMorphismDMStacks (Z₀.openComplement X).2.left)
    (hjdim : IsPureRelativeDimensionDMStacks (Z₀.openComplement X).2.left 0)
    (k : ℤ) (W : IntegralClosedSubstack (Z₀.openComplement X).1)
    (hW : W.dimension = if 0 ≤ k + 0 + 1 then ((k + 0 + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum (Z₀.openComplement X).1 W)
    (f : (substackFunctionField (Z₀.openComplement X).1 W)ˣ) :
    ∃ ε : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k,
      ε ∈ rationalEquivalenceSubspace K X hX k ∧
      flatPullbackCycleMap hU hX (Z₀.openComplement X).2 hj 0 hjdim
        (flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2 hj 0 hjdim) k ε =
      cyclePushforward
        ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated, ν.sourceWhole.isFiniteType⟩
        hU
        (show ν.source.toOver ⟶ (Z₀.openComplement X).1.toOver from ν.nu ≫ ClosedSubstack.inclusionOver (Z₀.openComplement X).1 W.W)
        (normalization_pushforward_proper (Z₀.openComplement X).1 W ν)
        (k + 0)
        (principalDivisor K (Z₀.openComplement X).1 (k + 0) W hW ν f) := by
  obtain ⟨Wbar, hWbar0, hcomp, huniq⟩ :=
    localizationGeneratorClosure X Z₀ hX hU hj hjdim k W hW
  have hWbar : Wbar.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥ := by
    simpa using hWbar0
  have hlen := localizationGeneratorClosureLength X Z₀ W Wbar hcomp
  obtain ⟨νbar, fbar, r, i, e, hWsq, hSsq, he, heS, hfield⟩ :=
    localizationGeneratorNormalizationExtension X Z₀ W ν f Wbar hcomp
  refine ⟨cyclePushforward
      ⟨νbar.sourceWhole.isDeligneMumford, νbar.sourceWhole.isSeparated,
        νbar.sourceWhole.isFiniteType⟩
      hX (show νbar.source.toOver ⟶ X.toOver from
        νbar.nu ≫ ClosedSubstack.inclusionOver X Wbar.W)
      (normalization_pushforward_proper X Wbar νbar) k
      (principalDivisor K X k Wbar hWbar νbar fbar), ?_, ?_⟩
  · rw [rationalEquivalenceSubspace_eq]
    exact Submodule.subset_span ⟨Wbar, hWbar, νbar, fbar, rfl⟩
  · exact localizationGeneratorPullback X Z₀ hX hU hj hjdim k W hW ν f Wbar hWbar νbar fbar
      r i e hWsq hSsq he heS hfield hlen hcomp huniq

end HodgeAtoms.Stack
