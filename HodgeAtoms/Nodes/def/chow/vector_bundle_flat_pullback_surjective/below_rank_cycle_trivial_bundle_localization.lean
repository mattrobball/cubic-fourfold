module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_closed_induction
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_trivializing_open
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_bundle_pullback
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_glue
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_closed_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_good

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Localization (general) step of the below-rank triviality: knowing the statement for every
*globally trivial* rank bundle (its carrier `O_X`-module isomorphic on `X` to the product of
`r` copies of `O_X`), derive it for an arbitrary finite locally free bundle by
reducing along a cover on which the bundle is trivial and gluing the rational equivalences.
The hypothesis `hfree` is the statement of `vector_bundle_below_rank_cycle_trivial_bundle`.
This is strictly a different problem from the parent: it isolates the cover/gluing argument
from the geometric heart. -/
@[blueprint "vector_bundle_below_rank_cycle_trivial_bundle.localization"]
theorem vectorBundleBelowRankCycleLocalization
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hfree : ∀ (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
      (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E),
      (E.carrier ≅
        CategoryTheory.Limits.limit (CategoryTheory.Discrete.functor
          (fun _ : ULift.{u} (Fin r) => _root_.SheafOfModules.unit
            (TauCeti.SheafOfModules.ringCatSheaf
              (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))))) →
      let V : StackOver (Spec (CommRingCat.of K)) := ⟨bundle.total, bundle.proj.vcomp X.toBase⟩
      ∀ (hV : IsDeligneMumford V.X ∧
            dmFiniteTypeProperStacks.IsSeparatedStack V ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack V)
        (d : ℤ) (hd : d < 0)
        (W : {W : IntegralSubstack.IntegralClosedSubstack V //
          W.dimension = WithBot.some (Int.toNat (d + (r : ℤ)) : ℕ∞) ∧
            0 ≤ d + (r : ℤ)}),
          Finsupp.single W (1 : ℚ) ∈ rationalEquivalenceSubspace K V hV (d + (r : ℤ))) :
    ∀ (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
      (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E),
      let V : StackOver (Spec (CommRingCat.of K)) := ⟨bundle.total, bundle.proj.vcomp X.toBase⟩
      ∀ (hV : IsDeligneMumford V.X ∧
            dmFiniteTypeProperStacks.IsSeparatedStack V ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack V)
        (d : ℤ) (hd : d < 0)
        (W : {W : IntegralSubstack.IntegralClosedSubstack V //
          W.dimension = WithBot.some (Int.toNat (d + (r : ℤ)) : ℕ∞) ∧
            0 ≤ d + (r : ℤ)}),
          Finsupp.single W (1 : ℚ) ∈ rationalEquivalenceSubspace K V hV (d + (r : ℤ)) := by
  suffices key : ∀ a : {Y : StackOver (Spec (CommRingCat.of K)) //
        IsDeligneMumford Y.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
            dmFiniteTypeProperStacks.IsFiniteTypeStack Y},
      ∀ (r : ℕ) (E : StackFiniteLocallyFreeModule a.1.X)
        (bundle : AlgebraicVectorBundleTotalSpaceZeroSection a.1.X a.2.1 r E),
        let V : StackOver (Spec (CommRingCat.of K)) :=
          ⟨bundle.total, bundle.proj.vcomp a.1.toBase⟩
        ∀ (hV : IsDeligneMumford V.X ∧
              dmFiniteTypeProperStacks.IsSeparatedStack V ∧
                dmFiniteTypeProperStacks.IsFiniteTypeStack V)
            (d : ℤ) (hd : d < 0)
            (W : {W : IntegralSubstack.IntegralClosedSubstack V //
              W.dimension = WithBot.some (Int.toNat (d + (r : ℤ)) : ℕ∞) ∧
                0 ≤ d + (r : ℤ)}),
              Finsupp.single W (1 : ℚ) ∈
                rationalEquivalenceSubspace K V hV (d + (r : ℤ)) by
    exact key ⟨X, hX⟩
  intro a
  refine vectorBundleBelowRankCycleLocalizationClosedInduction.induction
    (C := fun a => ∀ (r : ℕ) (E : StackFiniteLocallyFreeModule a.1.X)
      (bundle : AlgebraicVectorBundleTotalSpaceZeroSection a.1.X a.2.1 r E),
      let V : StackOver (Spec (CommRingCat.of K)) :=
        ⟨bundle.total, bundle.proj.vcomp a.1.toBase⟩
      ∀ (hV : IsDeligneMumford V.X ∧
            dmFiniteTypeProperStacks.IsSeparatedStack V ∧
              dmFiniteTypeProperStacks.IsFiniteTypeStack V)
          (d : ℤ) (hd : d < 0)
          (W : {W : IntegralSubstack.IntegralClosedSubstack V //
            W.dimension = WithBot.some (Int.toNat (d + (r : ℤ)) : ℕ∞) ∧
              0 ≤ d + (r : ℤ)}),
            Finsupp.single W (1 : ℚ) ∈
              rationalEquivalenceSubspace K V hV (d + (r : ℤ))) a ?_
  rintro ⟨Y, hY⟩ ih r E bundle
  rcases vectorBundleBelowRankCycleLocalizationTrivializingOpen Y hY r E bundle.rank_eq with
    htriv | ⟨Z₀, hZne, S, p, _hne, hp, het, hT, ⟨htrivT⟩⟩
  · obtain ⟨htriv⟩ := htriv
    exact vectorBundleBelowRankCycleTrivialBundle Y hY r E bundle htriv
  · obtain ⟨hZ, _hZproper⟩ := chowLocalizationClosedProper Y Z₀ hY
    have hU := chowLocalizationOpenGood Y Z₀ hY
    obtain ⟨bundle_Z, φZ, sqZ, hsqZapex, hsqZfst, hsqZsnd⟩ :=
      vectorBundleBelowRankCycleLocalizationBundlePullback hZ hY
        (Z₀.inclusionOver Y) r E bundle
    obtain ⟨bundle_U, φU, sqU, hsqUapex, hsqUfst, hsqUsnd⟩ :=
      vectorBundleBelowRankCycleLocalizationBundlePullback hU hY
        (Z₀.openComplement Y).2 r E bundle
    obtain ⟨bundle_T, φT, sqT, hsqTapex, hsqTfst, hsqTsnd⟩ :=
      vectorBundleBelowRankCycleLocalizationBundlePullback hT hU p r _ bundle_U
    have hvanishT := vectorBundleBelowRankCycleTrivialBundle _ hT r _ bundle_T htrivT
    have hvanishZ := ih ⟨Z₀.toStackOver Y, hZ⟩ ⟨Z₀, hZne, rfl⟩ r _ bundle_Z
    exact vectorBundleBelowRankCycleLocalizationGlue Y hY r E bundle Z₀ hZ hU
      bundle_Z φZ sqZ hsqZapex hsqZfst hsqZsnd
      bundle_U φU sqU hsqUapex hsqUfst hsqUsnd hvanishZ
      (fun hVU d hd W => vectorBundleBelowRankCycleLocalizationTransfer
        _ hU r _ bundle_U S p hp het hT bundle_T φT sqT hsqTapex hsqTfst hsqTsnd
        (d + (r : ℤ)) (fun hVT => hvanishT hVT d hd) hVU W)

end HodgeAtoms.Stack
