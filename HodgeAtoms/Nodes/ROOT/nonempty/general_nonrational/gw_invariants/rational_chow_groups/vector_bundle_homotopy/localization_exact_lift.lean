module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_exact_lift_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace.api
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.RingTheory.Nagata

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Rational equivalences on the open complement lift through the cycle-level flat
pullback: every rational `k`-cycle of `U` rationally equivalent to zero is the flat
pullback of a rational `k`-cycle of `X` rationally equivalent to zero. -/
@[blueprint "localization_exact_lift"]
theorem chowLocalizationRatEquivLift
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hU : IsDeligneMumford (Z₀.openComplement X).1.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.openComplement X).1 ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.openComplement X).1)
    (hj : IsFlatMorphismDMStacks (Z₀.openComplement X).2.left)
    (hjdim : IsPureRelativeDimensionDMStacks (Z₀.openComplement X).2.left 0)
    (k : ℤ) (δ : rationalCycleGroupDMStack (Z₀.openComplement X).1 hU.1 hU.2.1 hU.2.2 (k + 0))
    (hδ : δ ∈ rationalEquivalenceSubspace K (Z₀.openComplement X).1 hU (k + 0)) :
    ∃ ε : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k,
      ε ∈ rationalEquivalenceSubspace K X hX k ∧
      flatPullbackCycleMap hU hX (Z₀.openComplement X).2 hj 0 hjdim
        (flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2 hj 0 hjdim) k ε = δ := by
  rw [rationalEquivalenceSubspace_eq] at hδ
  induction hδ using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨W, hW, ν, f, hz⟩ := hz
    rw [hz]
    exact chowLocalizationRatEquivLiftGenerator X Z₀ hX hU hj hjdim k W hW ν f
  | zero =>
    exact ⟨0, zero_mem _, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨ex, hexR, hex⟩ := hx
    obtain ⟨ey, heyR, hey⟩ := hy
    refine ⟨ex + ey, add_mem hexR heyR, ?_⟩
    rw [map_add, hex, hey]
  | smul c x _ hx =>
    obtain ⟨ex, hexR, hex⟩ := hx
    refine ⟨c • ex, Submodule.smul_mem _ c hexR, ?_⟩
    rw [map_smul, hex]

end HodgeAtoms.Stack
