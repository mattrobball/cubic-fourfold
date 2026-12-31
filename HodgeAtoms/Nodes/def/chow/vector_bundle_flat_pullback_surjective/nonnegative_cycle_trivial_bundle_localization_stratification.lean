module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.finite_etale_bundle_trivialization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_bundle_pullback
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.nonnegative_cycle_trivial_bundle_localization_stratification_trivializing_cover
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.nonnegative_cycle_trivial_bundle_localization_stratification_flat_pure_base_change
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dm_vector_bundle_flat_base_change
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_over_field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_closed_good
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_good
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_flat

public noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Over a nonempty base, take a proper closed part and a nonempty open
complement with a finite étale scheme cover trivializing the bundle upstairs.
Keep the two cartesian restrictions and the flatness and dimension data. -/
@[blueprint "vector_bundle_nonnegative_cycle_trivial_bundle.localization_stratification"]
theorem vectorBundleNonnegativeCycleTrivialBundleLocalizationStratification
    {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E)
    (hV : IsDeligneMumford bundle.total ∧
      dmFiniteTypeProperStacks.IsSeparatedStack ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack ⟨bundle.total, bundle.proj.vcomp X.toBase⟩)
    (hf : IsFlatMorphismDMStacks bundle.proj)
    (hr : IsPureRelativeDimensionDMStacks bundle.proj r)
    (hne : Nonempty (dmFiniteTypeProperStacks.points X.X)) :
    ∃ (Z₀ : ClosedSubstack X.X), Z₀ ≠ ClosedSubstack.top X.X ∧
      Nonempty (dmFiniteTypeProperStacks.points (Z₀.openComplement X).1.X) ∧
      ∃ (hZ : IsDeligneMumford (Z₀.toStackOver X).X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.toStackOver X) ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.toStackOver X))
        (hU : IsDeligneMumford (Z₀.openComplement X).1.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.openComplement X).1 ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.openComplement X).1)
        (bundleZ : AlgebraicVectorBundleTotalSpaceZeroSection (Z₀.toStackOver X).X hZ.1 r
          (stackFiniteLocallyFree_pullback (Z₀.inclusionOver X).left E))
        (bundleU : AlgebraicVectorBundleTotalSpaceZeroSection (Z₀.openComplement X).1.X hU.1 r
          (stackFiniteLocallyFree_pullback (Z₀.openComplement X).2.left E))
        (triv : FiniteEtaleBundleTrivialization (Z₀.openComplement X).1 r
          (stackFiniteLocallyFree_pullback (Z₀.openComplement X).2.left E))
        (hVZ : IsDeligneMumford bundleZ.total ∧
            dmFiniteTypeProperStacks.IsSeparatedStack
              ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩ ∧
            dmFiniteTypeProperStacks.IsFiniteTypeStack
              ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩)
          (hfZ : IsFlatMorphismDMStacks bundleZ.proj)
          (hrZ : IsPureRelativeDimensionDMStacks bundleZ.proj r)
          (hVU : IsDeligneMumford bundleU.total ∧
            dmFiniteTypeProperStacks.IsSeparatedStack
              ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩ ∧
            dmFiniteTypeProperStacks.IsFiniteTypeStack
              ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩)
          (hfU : IsFlatMorphismDMStacks bundleU.proj)
          (hrU : IsPureRelativeDimensionDMStacks bundleU.proj r)
          (gVZ : StackOver.Hom ⟨bundleZ.total, bundleZ.proj.vcomp (Z₀.toStackOver X).toBase⟩
            ⟨bundle.total, bundle.proj.vcomp X.toBase⟩)
          (eVZ : (gVZ.left ≫ bundle.proj : bundleZ.total.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅
            bundleZ.proj ≫ (Z₀.inclusionOver X).left)
          (sqVZ : TwoCartesianSquare bundle.proj (Z₀.inclusionOver X).left)
          (gVU : StackOver.Hom ⟨bundleU.total, bundleU.proj.vcomp (Z₀.openComplement X).1.toBase⟩
            ⟨bundle.total, bundle.proj.vcomp X.toBase⟩)
          (hgVUflat : IsFlatMorphismDMStacks gVU.left)
          (hgVUpure : IsPureRelativeDimensionDMStacks gVU.left 0)
          (eVU : (gVU.left ≫ bundle.proj : bundleU.total.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅
            bundleU.proj ≫ (Z₀.openComplement X).2.left)
          (sqVU : TwoCartesianSquare bundle.proj (Z₀.openComplement X).2.left),
          sqVZ.apex = bundleZ.total.toSchPseudofunctor ∧
            HEq sqVZ.fst gVZ.left ∧ HEq sqVZ.snd bundleZ.proj ∧ HEq sqVZ.comm eVZ ∧
          sqVU.apex = bundleU.total.toSchPseudofunctor ∧
            HEq sqVU.fst gVU.left ∧ HEq sqVU.snd bundleU.proj ∧ HEq sqVU.comm eVU := by
  have hrank : ∀ (x : Pseudofunctor.CoGrothendieck X.X.toSchPseudofunctor) (t : x.base),
      (E.pullback x).rank t = r :=
    fun x t => bundle.toBundleTotalGeography.rank_eq x t
  obtain ⟨Z₀, hZ₀ne, hUne, ⟨triv⟩⟩ :=
    vectorBundleNonnegativeCycleTrivialBundleLocalizationStratificationTrivializingCover
      X hX r E hrank hne
  have hZ := chowLocalizationClosedGood X Z₀ hX
  have hU := chowLocalizationOpenGood X Z₀ hX
  obtain ⟨hopenFlat, hopenPure, -⟩ := chowLocalizationOpenFlat X Z₀ hX
  obtain ⟨bundleU, hVU, hfU, hrU, gVU, hgVUflat, hgVUpure, eVU, sqVU, hpeU, hfstU, hsndU,
    hcommU⟩ :=
    dmVectorBundleFlatBaseChange hX hU (Z₀.openComplement X).2 hopenFlat hopenPure E bundle
      hV hf hr
  obtain ⟨bundleZ, gVZ, sqVZ, hapexZ, hfstZ, hsndZ⟩ :=
    vectorBundleBelowRankCycleLocalizationBundlePullback hZ hX (Z₀.inclusionOver X) r E bundle
  obtain ⟨hg1, hg2, hg3, apex, fst, snd, comm, hequiv⟩ := sqVZ
  subst hapexZ
  have hfstZ' : fst = gVZ.left := eq_of_heq hfstZ
  subst hfstZ'
  have hsndZ' : snd = bundleZ.proj := eq_of_heq hsndZ
  subst hsndZ'
  obtain ⟨hfZ, hrZ⟩ := twoCartesianSquare_snd_flat_pure
    (sq := ⟨hg1, hg2, hg3, bundleZ.total.toSchPseudofunctor, gVZ.left, bundleZ.proj, comm,
      hequiv⟩) hf hr
  have hVZ := bundleTotalSpace_isSeparatedDMFiniteType_overBase (Z₀.toStackOver X) hZ r
    (stackFiniteLocallyFree_pullback (Z₀.inclusionOver X).left E) bundleZ
  refine ⟨Z₀, hZ₀ne, hUne, hZ, hU, bundleZ, bundleU, triv, hVZ, hfZ, hrZ, hVU, hfU, hrU,
    gVZ, comm, ⟨hg1, hg2, hg3, _, _, _, comm, hequiv⟩, gVU, hgVUflat, hgVUpure, eVU, sqVU,
    ⟨rfl, HEq.refl _, HEq.refl _, HEq.refl _, hpeU, hfstU, hsndU, hcommU⟩⟩

end HodgeAtoms.Stack
