module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_rationally_trivial

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Negative base degree: an integral cycle generator of dimension `d + r` with `d < 0` is
already rationally trivial on the total space, so the zero class on the base lifts it. -/
@[blueprint "vector_bundle_flat_pullback_surjective_cycle_lift_negative_degree"]
theorem vectorBundleFlatPullbackSurjectiveCycleLiftNegativeDegree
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
      (d : ℤ) (hd : d < 0)
      (W : {W : IntegralSubstack.IntegralClosedSubstack V //
        W.dimension = WithBot.some (Int.toNat (d + (r : ℤ)) : ℕ∞) ∧
          0 ≤ d + (r : ℤ)}),
        ∃ x : (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d ⧸
            rationalEquivalenceSubspace K X hX d),
          FlatPullback K hV hX π hf r hr d x =
            (rationalEquivalenceSubspace K V hV (d + (r : ℤ))).mkQ
              (Finsupp.single W (1 : ℚ)) := by
  intro V π hV hf hr d hd W
  refine ⟨0, ?_⟩
  rw [map_zero]
  have hmem : (Finsupp.single W (1 : ℚ) :
      rationalCycleGroupDMStack V hV.1 hV.2.1 hV.2.2 (d + (r : ℤ)))
      ∈ rationalEquivalenceSubspace K V hV (d + (r : ℤ)) :=
    vectorBundleBelowRankCycleRationallyTrivial X hX r E bundle hV d hd W
  rw [Submodule.mkQ_apply]
  exact ((Submodule.Quotient.mk_eq_zero _).mpr hmem).symm

end HodgeAtoms.Stack
