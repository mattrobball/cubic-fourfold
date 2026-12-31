module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_presentation_partition
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped BigOperators

namespace HodgeAtoms.Stack

universe u v

/-- A single finite clopen partition on which a given family has constant
rank piece by piece. The proper and flat structures are those of the
inclusions of the partition. -/
@[blueprint "stack_bundle_rank_partition"]
structure StackBundleRankPartition
    {k : Type u} [Field k] (Y : StackOver (Spec (CommRingCat.of k)))
    (hY : IsSeparatedDMFiniteType Y)
    {ι : Type v} (F : ι → StackFiniteLocallyFreeModule Y.X) where
  size : ℕ
  partition : ConePresentationPartition Y (Fin size)
  good : ∀ a, IsSeparatedDMFiniteType ((partition.piece a).toStackOver Y)
  proper : ∀ a, IsProperMorphismDMStacks (good a) hY ((partition.piece a).inclusionOver Y)
  flat : ∀ a, IsFlatMorphismDMStacks ((partition.piece a).inclusionOver Y).left
  relDim : ∀ a, IsPureRelativeDimensionDMStacks ((partition.piece a).inclusionOver Y).left 0
  rank : ι → Fin size → ℕ
  hasRank : ∀ i a (x : ((partition.piece a).toStackOver Y).X.toSchPseudofunctor.CoGrothendieck)
    (t : x.base),
    ((stackFiniteLocallyFree_pullback ((partition.piece a).inclusionOver Y).left
      (F i)).pullback x).rank t = rank i a

end HodgeAtoms.Stack
