module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.nonnegative_cycle_trivial_bundle_localization_recursion
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.nonnegative_cycle_trivial_bundle_localization_stratification
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.nonnegative_cycle_trivial_bundle_localization_gluing

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Localization step of the nonnegative-degree cycle lift: knowing the lift for every
*globally trivial* rank bundle over every separated finite-type Deligne–Mumford stack
(the hypothesis `hfree`, which is the statement of
`vector_bundle_nonnegative_cycle_trivial_bundle`), derive it for an arbitrary finite
locally free bundle by finite étale transfer on open strata and Chow localization. -/
@[blueprint "vector_bundle_nonnegative_cycle_trivial_bundle.localization"]
theorem vectorBundleNonnegativeCycleTrivialBundleLocalization
    {K : Type u} [Field K]
    (hfree : ∀ (Y : StackOver (Spec (CommRingCat.of K)))
      (hY : IsDeligneMumford Y.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
      (r : ℕ) (E : StackFiniteLocallyFreeModule Y.X)
      (bundle : AlgebraicVectorBundleTotalSpaceZeroSection Y.X hY.1 r E),
      (E.carrier ≅
        CategoryTheory.Limits.limit (CategoryTheory.Discrete.functor
          (fun _ : ULift.{u} (Fin r) => _root_.SheafOfModules.unit
            (TauCeti.SheafOfModules.ringCatSheaf
              (StackBigFlatSite.structureSheaf Y.X.toSchPseudofunctor Y.X.isGroupoid))))) →
      let V : StackOver (Spec (CommRingCat.of K)) := ⟨bundle.total, bundle.proj.vcomp Y.toBase⟩
      let π : StackOver.Hom V Y := Over.homMk bundle.proj rfl
      ∀ (hV : IsDeligneMumford V.X ∧
            dmFiniteTypeProperStacks.IsSeparatedStack V ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack V)
        (hf : IsFlatMorphismDMStacks π.left) (hr : IsPureRelativeDimensionDMStacks π.left r)
        (d : ℤ) (hd : 0 ≤ d)
        (W : {W : IntegralSubstack.IntegralClosedSubstack V //
          W.dimension = WithBot.some (Int.toNat (d + (r : ℤ)) : ℕ∞) ∧
            0 ≤ d + (r : ℤ)}),
          ∃ x : (rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 d ⧸
              rationalEquivalenceSubspace K Y hY d),
            FlatPullback K hV hY π hf r hr d x =
              (rationalEquivalenceSubspace K V hV (d + (r : ℤ))).mkQ
                (Finsupp.single W (1 : ℚ))) :
    ∀ (X : StackOver (Spec (CommRingCat.of K)))
      (hX : IsDeligneMumford X.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
      (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
      (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E),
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
  have step : ∀ (X : StackOver (Spec (CommRingCat.of K)))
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
        let VZ : StackOver (Spec (CommRingCat.of K)) :=
            ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩
        let πZ : StackOver.Hom VZ (Z₀.toStackOver X) := Over.homMk bundleZ.proj rfl
        ∀ (hVZ : IsDeligneMumford VZ.X ∧
              dmFiniteTypeProperStacks.IsSeparatedStack VZ ∧
              dmFiniteTypeProperStacks.IsFiniteTypeStack VZ)
          (hfZ : IsFlatMorphismDMStacks πZ.left) (hrZ : IsPureRelativeDimensionDMStacks πZ.left r)
          (d : ℤ) (hd : 0 ≤ d)
          (W : {W : IntegralSubstack.IntegralClosedSubstack VZ //
            W.dimension = WithBot.some (Int.toNat (d + (r : ℤ)) : ℕ∞) ∧
              0 ≤ d + (r : ℤ)}),
            ∃ x : (rationalCycleGroupDMStack (Z₀.toStackOver X) hZ.1 hZ.2.1 hZ.2.2 d ⧸
                rationalEquivalenceSubspace K (Z₀.toStackOver X) hZ d),
              FlatPullback K hVZ hZ πZ hfZ r hrZ d x =
                (rationalEquivalenceSubspace K VZ hVZ (d + (r : ℤ))).mkQ
                  (Finsupp.single W (1 : ℚ))) →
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
    intro X hX r E bundle IH V π hV hf hr d hd W
    -- An integral generator supplies a point, so no stratum is required for the empty base.
    have hne : Nonempty (dmFiniteTypeProperStacks.points X.X) := by
      letI := dmFiniteTypeProperStacks.pointsTopology W.val.W.toStack
      letI : IrreducibleSpace (dmFiniteTypeProperStacks.points W.val.W.toStack) :=
        W.val.irreducible
      exact Nonempty.map (fun w => stackPointsMap bundle.proj (W.val.W.pointsMap w)) inferInstance
    obtain ⟨Z₀, hZ₀, _, hZ, hU, bundleZ, bundleU, triv, hVZ, hfZ, hrZ, hVU, hfU, hrU,
      gVZ, eVZ, sqVZ, gVU, hgVUflat, hgVUpure, eVU, sqVU, hvz1, hvz2, hvz3, hvz4, hvu1, hvu2, hvu3, hvu4⟩ :=
      vectorBundleNonnegativeCycleTrivialBundleLocalizationStratification
        X hX r E bundle hV hf hr hne
    exact vectorBundleNonnegativeCycleTrivialBundleLocalizationGluing hfree X hX r E bundle
      hV hf hr d hd W Z₀ hZ₀ hZ hU bundleZ bundleU triv hVZ hfZ hrZ hVU hfU hrU
      gVZ eVZ sqVZ gVU hgVUflat hgVUpure eVU sqVU ⟨hvz1, hvz2, hvz3, hvz4⟩ ⟨hvu1, hvu2, hvu3, hvu4⟩ (IH Z₀ hZ₀ hZ bundleZ)
  intro X hX r E bundle
  exact vectorBundleNonnegativeCycleTrivialBundleLocalizationRecursion
    (fun X hX r E bundle =>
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
              (Finsupp.single W (1 : ℚ)))
    step X hX r E bundle

end HodgeAtoms.Stack
