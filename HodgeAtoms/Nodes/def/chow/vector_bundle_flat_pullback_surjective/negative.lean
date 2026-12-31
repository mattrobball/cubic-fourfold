module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.negative_degree_of_singles
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_rationally_trivial

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Flat pullback along a vector bundle total space is surjective in negative degrees. -/
@[blueprint "vector_bundle_flat_pullback_surjective_negative"]
theorem vectorBundleFlatPullbackSurjectiveNegative
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E) :
    let V : StackOver (Spec (CommRingCat.of K)) := ⟨bundle.total, bundle.proj.vcomp X.toBase⟩
    let π : StackOver.Hom V X := Over.homMk bundle.proj rfl
    ∀ (hV : IsDeligneMumford V.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack V ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack V)
      (hf : IsFlatMorphismDMStacks π.left) (hr : IsPureRelativeDimensionDMStacks π.left r)
      (d : ℤ), d < 0 →
        Function.Surjective (FlatPullback K hV hX π hf r hr d) := by
  intro V π hV hf hr d hd
  exact negativeDegreeFlatPullbackSurjectiveOfSingles X hX r E bundle hV hf hr d
    (fun W => vectorBundleBelowRankCycleRationallyTrivial X hX r E bundle hV d hd W)

end HodgeAtoms.Stack
