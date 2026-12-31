module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.vectorBundleZeroSectionOver
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_scaling_curve.stack_vector_bundle_zero_section_proper
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_scaling_curve.vector_bundle_below_rank_principal_multiple

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A single normalized principal divisor accounts for a nonzero multiple of the
below-rank cycle. In particular the zero-section correction may be taken to be zero. -/
@[blueprint "vector_bundle_below_rank_cycle_trivial_bundle.scaling_curve"]
theorem vectorBundleBelowRankCycleTrivialBundleScalingCurve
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
      ∃ (Z : IntegralSubstack.IntegralClosedSubstack V)
        (hZ : Z.dimension =
          if 0 ≤ (d + (r : ℤ)) + 1 then (((d + (r : ℤ)) + 1).toNat : WithBot ℕ∞) else ⊥)
        (ν : IntegralSubstack.normalizationDatum V Z)
        (f : (substackFunctionField V Z)ˣ)
        (c : ℚ) (hc : c ≠ 0)
        (u : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 (d + (r : ℤ)))
        (h0 : IsProperMorphismDMStacks hX hV (vectorBundleZeroSectionOver X hX.1 E bundle)),
        cyclePushforward
            ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
              ν.sourceWhole.isFiniteType⟩
            hV
            (show ν.source.toOver ⟶ V.toOver from
              ν.nu ≫ ClosedSubstack.inclusionOver V Z.W)
            (normalization_pushforward_proper V Z ν)
            (d + (r : ℤ))
            (IntegralSubstack.principalDivisor K V (d + (r : ℤ)) Z hZ ν f)
          = c • Finsupp.single W (1 : ℚ) +
            cyclePushforward hX hV (vectorBundleZeroSectionOver X hX.1 E bundle) h0
              (d + (r : ℤ)) u := by
  intro V π hV d hd W
  obtain ⟨Y, hY, μ, f, a, ha, hnorm⟩ :=
    vectorBundleBelowRankPrincipalMultiple X hX r E bundle htriv hV (d + (r : ℤ))
      (by omega) W
  refine ⟨Y, hY, μ, f, a, ha, 0, stackVectorBundle_zeroSection_proper X hX E bundle hV, ?_⟩
  rw [map_zero, add_zero]
  exact hnorm

end HodgeAtoms.Stack
