module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.section_pair_cover_refinement_of_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover

@[expose] public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Refine the target into affine étale charts, each equipped with a local lift to a member
of a given covering family on the source. This is the chart-cover step in pullback of
étale-locally perfect complexes. -/
@[blueprint "etale_perfect_pullback_affine_cover"]
theorem etalePerfectPullbackAffineCover {X Y : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (I : Type (u + 2)) (U : I → AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (hU : (etaleTopology X.toSchPseudofunctor).CoversTop U) :
    ∃ (J : Type (u + 2)) (V : J → AlgebraicSpaceEtaleObject Y.toSchPseudofunctor),
      (etaleTopology Y.toSchPseudofunctor).CoversTop V ∧
      ∀ j, IsAffineEtaleObject (V j) ∧
        ∃ i : I, Nonempty ((sectionPairPresheaf g (U i) hX hY).obj (op (V j))) := by
  -- The family: the affine objects of `Y_et` carrying a section of the section-pair presheaf
  -- of some member of the given source cover.
  refine ⟨ULift.{u + 2, u + 1} {Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor //
      IsAffineEtaleObject Z ∧ ∃ i : I, Nonempty ((sectionPairPresheaf g (U i) hX hY).obj (op Z))},
    fun j => (ULift.down j).val, ?_,
    fun j => ⟨(ULift.down j).2.1, (ULift.down j).2.2⟩⟩
  intro W
  obtain ⟨S, hS, hSec⟩ := sectionPairCoverRefinementOfCover g hX hY I U hU W
  refine (etaleTopology Y.toSchPseudofunctor).superset_covering ?_
    ((etaleTopology Y.toSchPseudofunctor).bind_covering hS fun W' _ _ =>
      affineEtale_coversByProperty Y.toSchPseudofunctor W')
  rintro Z f ⟨W', l, k, hf, hgen, rfl⟩
  obtain ⟨Y', k', l', hY', rfl⟩ := hgen
  obtain ⟨i, hsec⟩ := hSec k hf
  exact ⟨ULift.up ⟨Y', hY', ⟨i, Nonempty.map
    ((sectionPairPresheaf g (U i) hX hY).map l'.op) hsec⟩⟩, ⟨k'⟩⟩

end HodgeAtoms.Stack
