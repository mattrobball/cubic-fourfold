module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For the total space of a rank-`r` vector bundle on a Deligne–Mumford stack, every integral
cycle of dimension `d + r` with `d < 0` is zero modulo rational equivalence. The proof follows
Fulton, Intersection Theory, §1.9 Proposition 1.9 and Kresch, Cycle groups for Artin stacks
(1999), §2.1–§3 (homotopy invariance of rational Chow groups, reduction to rank 1, and an
explicit rational equivalence on the closure of the image times `A^1`); the earlier reduction
via `vector_bundle_total_substack_dimension_ge_rank` was false and has been retired. -/
@[blueprint "vector_bundle_below_rank_cycle_rationally_trivial"]
theorem vectorBundleBelowRankCycleRationallyTrivial
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E) :
    let V : StackOver (Spec (CommRingCat.of K)) := ⟨bundle.total, bundle.proj.vcomp X.toBase⟩
    let π : StackOver.Hom V X := Over.homMk bundle.proj rfl
    ∀ (hV : IsDeligneMumford V.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack V ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack V)
      (d : ℤ) (hd : d < 0)
      (W : {W : IntegralSubstack.IntegralClosedSubstack V //
        W.dimension = WithBot.some (Int.toNat (d + (r : ℤ)) : ℕ∞) ∧
          0 ≤ d + (r : ℤ)}),
        Finsupp.single W (1 : ℚ) ∈ rationalEquivalenceSubspace K V hV (d + (r : ℤ)) := by
  exact vectorBundleBelowRankCycleLocalization X hX
    (fun r E bundle htriv => vectorBundleBelowRankCycleTrivialBundle X hX r E bundle htriv)
    r E bundle

end HodgeAtoms.Stack
