module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.negative
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.cycle_lift

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Flat pullback along a vector bundle total space is surjective on the quotient
presentation of rational Chow groups. -/
@[blueprint "vector_bundle_flat_pullback_surjective"]
theorem vectorBundleFlatPullbackSurjective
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
      (d : ℤ),
        Function.Surjective (FlatPullback K hV hX π hf r hr d) := by
  intro V π hV hf hr d
  by_cases hd : 0 ≤ d
  · intro y
    let R := rationalEquivalenceSubspace K V hV (d + (r : ℤ))
    obtain ⟨z, hz⟩ := R.mkQ_surjective y
    let f := FlatPullback K hV hX π hf r hr d
    have hgen : ∀ (W : {W : IntegralSubstack.IntegralClosedSubstack V //
        W.dimension = WithBot.some (Int.toNat (d + (r : ℤ)) : ℕ∞) ∧
          0 ≤ d + (r : ℤ)}),
        ∃ x : (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d ⧸
            rationalEquivalenceSubspace K X hX d),
          f x = R.mkQ (Finsupp.single W (1 : ℚ)) := by
      intro W
      exact vectorBundleFlatPullbackSurjectiveCycleLift X hX r E bundle hV hf hr d W
    let g : rationalCycleGroupDMStack V hV.1 hV.2.1 hV.2.2 (d + (r : ℤ)) →ₗ[ℚ]
        (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d ⧸
          rationalEquivalenceSubspace K X hX d) :=
      Finsupp.linearCombination ℚ (fun W => Classical.choose (hgen W))
    have hcomp : ∀ z : rationalCycleGroupDMStack V hV.1 hV.2.1 hV.2.2
        (d + (r : ℤ)), f (g z) = R.mkQ z := by
      intro z
      induction z using Finsupp.induction_linear with
      | zero => simp [g]
      | add a b ha hb => simp [ha, hb]
      | single W c =>
          calc
            f (g (Finsupp.single W c)) = f (c • Classical.choose (hgen W)) := by
              simp [g]
            _ = c • R.mkQ (Finsupp.single W (1 : ℚ)) := by
              rw [map_smul, Classical.choose_spec (hgen W)]
            _ = R.mkQ (c • Finsupp.single W (1 : ℚ)) := by rw [map_smul]
            _ = R.mkQ (Finsupp.single W c) := by
              congr 1
              simp [Finsupp.smul_single]
    refine ⟨g z, ?_⟩
    exact (hcomp z).trans hz
  · exact vectorBundleFlatPullbackSurjectiveNegative
      X hX r E bundle hV hf hr d (lt_of_not_ge hd)

end HodgeAtoms.Stack
