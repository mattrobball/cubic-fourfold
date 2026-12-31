module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dm_vector_bundle_pullback_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_total_space_exists

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Base change of a rank-`r` algebraic vector bundle total space along an arbitrary
morphism of separated finite-type Deligne–Mumford stacks over a field: the pulled-back
module (by `stackFiniteLocallyFree_pullback`) has a total space whose projection to the
new base is the base change of the original projection, i.e. the square formed by the
two projections and the two base morphisms is 2-Cartesian. The flat case is
`dm_vector_bundle_flat_base_change`; here no flatness is needed for the construction
itself, which is used for both the open inclusion and the closed inclusion in
`vector_bundle_below_rank_cycle_trivial_bundle.localization`. -/
@[blueprint "vector_bundle_below_rank_cycle_trivial_bundle.localization.bundle_pullback"]
theorem vectorBundleBelowRankCycleLocalizationBundlePullback
    {K : Type u} [Field K] {Y X : StackOver (Spec (CommRingCat.of K))}
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (f : StackOver.Hom Y X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E) :
    ∃ (bundle' : AlgebraicVectorBundleTotalSpaceZeroSection Y.X hY.1 r
        (stackFiniteLocallyFree_pullback f.left E))
      (φ : StackOver.Hom ⟨bundle'.total, bundle'.proj.vcomp Y.toBase⟩
        ⟨bundle.total, bundle.proj.vcomp X.toBase⟩),
      ∃ sq : TwoCartesianSquare bundle.proj f.left,
        sq.apex = bundle'.total.toSchPseudofunctor ∧ HEq sq.fst φ.left ∧
          HEq sq.snd bundle'.proj := by
  have hrank : ∀ (y : Pseudofunctor.CoGrothendieck Y.X.toSchPseudofunctor) (t : y.base),
      ((stackFiniteLocallyFree_pullback f.left E).pullback y).rank t = r := by
    intro y t
    exact bundle.rank_eq ((Pseudofunctor.CoGrothendieck.map f.left).obj y) t
  obtain ⟨bundle'⟩ := bundleGeometry_totalSpaceExists Y.X hY.1 r
    (stackFiniteLocallyFree_pullback f.left E) hrank
  obtain ⟨φ, _, sq, hapex, hfst, hsnd, _⟩ :=
    dmVectorBundlePullbackCartesian hX hY f E bundle bundle'
  exact ⟨bundle', φ, sq, hapex, hfst, hsnd⟩

end HodgeAtoms.Stack
