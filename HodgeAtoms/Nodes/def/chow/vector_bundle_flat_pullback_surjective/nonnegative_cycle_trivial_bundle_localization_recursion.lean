module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback

public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top

import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_closed_induction

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Noetherian recursion principle for the localization step: to prove a statement
for every rank-`r` bundle over every separated finite-type Deligne–Mumford stack over
`K`, it suffices to prove it assuming it for every bundle over every proper closed
substack of the base (with the pulled-back module). Termination is Noetherian
induction on closed substacks of the point space. -/
@[blueprint "vector_bundle_nonnegative_cycle_trivial_bundle.localization_recursion"]
theorem vectorBundleNonnegativeCycleTrivialBundleLocalizationRecursion
    {K : Type u} [Field K]
    (P : ∀ (X : StackOver (Spec (CommRingCat.of K)))
      (_hX : IsDeligneMumford X.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X),
      ∀ (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
        (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X _hX.1 r E), Prop)
    (step : ∀ (X : StackOver (Spec (CommRingCat.of K)))
      (hX : IsDeligneMumford X.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
      (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
      (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E),
      (∀ (Z₀ : ClosedSubstack X.X), Z₀ ≠ ClosedSubstack.top X.X →
        ∀ (hZ : IsDeligneMumford (Z₀.toStackOver X).X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.toStackOver X) ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.toStackOver X))
        (bundleZ : AlgebraicVectorBundleTotalSpaceZeroSection (Z₀.toStackOver X).X hZ.1 r
          (stackFiniteLocallyFree_pullback (Z₀.inclusionOver X).left E)),
          P (Z₀.toStackOver X) hZ r _ bundleZ) →
      P X hX r E bundle) :
    ∀ (X : StackOver (Spec (CommRingCat.of K)))
      (hX : IsDeligneMumford X.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
      (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
      (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E),
      P X hX r E bundle := by
  intro X hX
  -- Use well-foundedness for actual closed substacks. A proper thickening may leave
  -- the point space unchanged. The motive quantifies over all bundle data at once.
  let Q := fun y : {Y : StackOver (Spec (CommRingCat.of K)) //
        IsDeligneMumford Y.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
            dmFiniteTypeProperStacks.IsFiniteTypeStack Y} =>
    ∀ (r : ℕ) (E : StackFiniteLocallyFreeModule y.1.X)
      (b : AlgebraicVectorBundleTotalSpaceZeroSection y.1.X y.2.1 r E),
        P y.1 y.2 r E b
  refine (vectorBundleBelowRankCycleLocalizationClosedInduction (K := K)).induction
    (C := Q) ⟨X, hX⟩ ?_
  intro y ih r E b
  refine step y.1 y.2 r E b ?_
  intro Z hZ hgood bZ
  exact ih ⟨Z.toStackOver y.1, hgood⟩ ⟨Z, hZ, rfl⟩ r
    (stackFiniteLocallyFree_pullback (Z.inclusionOver y.1).left E) bZ

end HodgeAtoms.Stack
