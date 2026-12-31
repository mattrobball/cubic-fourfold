module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_scaling_curve
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_zero_section
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace.api

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Free-bundle core of the below-rank triviality: for the total space of a *globally trivial*
rank-`r` vector bundle (its `O_X`-module is isomorphic to `O_X^r` on `X`, not merely free on
each slice) over a separated finite-type Deligne–Mumford stack, every integral cycle
of dimension `d + r` with `d < 0` is zero modulo rational equivalence. This is the geometric
heart (homotopy triviality of `A^r`-fibres); the general (locally trivial) case is reduced to it
in `vector_bundle_below_rank_cycle_localization`. -/
@[blueprint "vector_bundle_below_rank_cycle_trivial_bundle"]
theorem vectorBundleBelowRankCycleTrivialBundle
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E)
    (htriv : E.carrier ≅
      CategoryTheory.Limits.limit (CategoryTheory.Discrete.functor
        (fun _ : ULift.{u} (Fin r) => _root_.SheafOfModules.unit
          (TauCeti.SheafOfModules.ringCatSheaf
            (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))))) :
    let V : StackOver (Spec (CommRingCat.of K)) := ⟨bundle.total, bundle.proj.vcomp X.toBase⟩
    let π : StackOver.Hom V X := Over.homMk bundle.proj rfl
    ∀ (hV : IsDeligneMumford V.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack V ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack V)
      (d : ℤ) (hd : d < 0)
      (W : {W : IntegralSubstack.IntegralClosedSubstack V //
        W.dimension = WithBot.some (Int.toNat (d + (r : ℤ)) : ℕ∞) ∧
          0 ≤ d + (r : ℤ)}),
        Finsupp.single W (1 : ℚ) ∈ rationalEquivalenceSubspace K V hV (d + (r : ℤ)) := by
  intro V π hV d hd W
  obtain ⟨Z, hZ, ν, f, c, hc, u, h0, heq⟩ :=
    vectorBundleBelowRankCycleTrivialBundleScalingCurve X hX r E bundle htriv hV d hd W
  have hgen : cyclePushforward
        ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
          ν.sourceWhole.isFiniteType⟩
        hV
        (show ν.source.toOver ⟶ V.toOver from
          ν.nu ≫ ClosedSubstack.inclusionOver V Z.W)
        (normalization_pushforward_proper V Z ν)
        (d + (r : ℤ))
        (IntegralSubstack.principalDivisor K V (d + (r : ℤ)) Z hZ ν f)
      ∈ rationalEquivalenceSubspace K V hV (d + (r : ℤ)) := by
    rw [rationalEquivalenceSubspace_eq]
    exact Submodule.subset_span ⟨Z, hZ, ν, f, rfl⟩
  have hmem0 := vectorBundleBelowRankCycleTrivialBundleZeroSection
    X hX r E bundle htriv hV h0 d hd W.2.2 u
  have hmain : c • Finsupp.single W (1 : ℚ)
      ∈ rationalEquivalenceSubspace K V hV (d + (r : ℤ)) := by
    have h2 : c • Finsupp.single W (1 : ℚ) = cyclePushforward
          ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
            ν.sourceWhole.isFiniteType⟩
          hV
          (show ν.source.toOver ⟶ V.toOver from
            ν.nu ≫ ClosedSubstack.inclusionOver V Z.W)
          (normalization_pushforward_proper V Z ν)
          (d + (r : ℤ))
          (IntegralSubstack.principalDivisor K V (d + (r : ℤ)) Z hZ ν f)
        - cyclePushforward hX hV (vectorBundleZeroSectionOver X hX.1 E bundle) h0
          (d + (r : ℤ)) u := by
      rw [heq, add_sub_cancel_right]
    rw [h2]
    exact Submodule.sub_mem _ hgen hmem0
  have h1 : Finsupp.single W (1 : ℚ) = c⁻¹ • (c • Finsupp.single W (1 : ℚ)) := by
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [h1]
  exact Submodule.smul_mem _ _ hmain

end HodgeAtoms.Stack
