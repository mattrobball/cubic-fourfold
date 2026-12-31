module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.nonnegative_cycle_trivial_bundle_rank_zero
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.nonnegative_cycle_trivial_bundle_rank_one
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.nonnegative_cycle_trivial_bundle_succ

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Nonnegative-degree core for a *globally trivial* rank-`r` vector bundle (its
`O_X`-module is isomorphic to `O_X^r` on `X`, not merely free on each slice) over a
separated finite-type Deligne–Mumford stack: every integral cycle of dimension
`d + r` with `0 ≤ d` is a flat pullback from the base. This is the geometric heart
(homotopy invariance for `A^r`-fibres); the general (locally trivial) case is reduced
to it in `vector_bundle_nonnegative_cycle_trivial_bundle.localization`. -/
@[blueprint "vector_bundle_nonnegative_cycle_trivial_bundle"]
theorem vectorBundleNonnegativeCycleTrivialBundle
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
      (hf : IsFlatMorphismDMStacks π.left) (hr : IsPureRelativeDimensionDMStacks π.left r)
      (d : ℤ) (hd : 0 ≤ d)
      (W : {W : IntegralSubstack.IntegralClosedSubstack V //
        W.dimension = WithBot.some (Int.toNat (d + (r : ℤ)) : ℕ∞) ∧
          0 ≤ d + (r : ℤ)}),
        ∃ x : (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d ⧸
            rationalEquivalenceSubspace K X hX d),
          FlatPullback K hV hX π hf r hr d x =
            (rationalEquivalenceSubspace K V hV (d + (r : ℤ))).mkQ
              (Finsupp.single W (1 : ℚ)) := by
  induction r generalizing X hX E with
  | zero =>
      exact vectorBundleNonnegativeCycleTrivialBundleRankZero X hX E bundle htriv
  | succ r ih =>
      exact vectorBundleNonnegativeCycleTrivialBundleSucc
        (fun Y hY E' bundle' htriv' =>
          vectorBundleNonnegativeCycleTrivialBundleRankOne Y hY E' bundle' htriv') r ih
        X hX E bundle htriv

end HodgeAtoms.Stack
