module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.geometric_morphism.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_normalizations
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.slice_comparison_square.etale
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.over_equivalence
public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- The postcomposition equivalence on small étale sites restricts to dense
equivalences on the slices, and lifts covering sieves. -/
theorem markedEtaleOverEquivalence {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (e : Bicategory.Equivalence Y.toSchPseudofunctor X.toSchPseudofunctor)
    (hg : IsRepresentableWith (HoldsViaSome @Etale) e.hom) :
    let F := etalePostcompFunctor (X := X) (Y := Y) e.hom hg
    let J := etaleTopology X.toSchPseudofunctor
    let K := etaleTopology Y.toSchPseudofunctor
    F.IsContinuous K J ∧ F.IsCocontinuous K J ∧ F.IsDenseSubsite K J ∧
    ∀ x, (Over.post (X := x) F).IsEquivalence ∧
      (Over.post (X := x) F).IsDenseSubsite (K.over x) (J.over (F.obj x)) := by
  intro F J K
  have hF : F.IsEquivalence := markedEtaleEquivalence (X := X) (Y := Y) e hg
  have hd : F.IsDenseSubsite K J :=
    { functorPushforward_mem_iff := fun {x S} =>
        (etalePostcomp_mem_topology_iff hX hY e.hom hg x S).symm }
  refine ⟨etalePostcomp_isContinuous hX hY e.hom hg, ?_, hd, ?_⟩
  · constructor
    intro x T hT
    rw [← F.functorPushforward_mem_iff K J]
    exact Functor.LocallyCoverDense.functorPushforward_functorPullback_mem (G := F) ⟨T,hT⟩
  · intro x
    have hp : (Over.post (X := x) F).IsEquivalence :=
      etalePostcompOver_isEquivalence hX e.hom hg x
    refine ⟨hp, { functorPushforward_mem_iff := ?_ }⟩
    intro W T
    rw [GrothendieckTopology.mem_over_iff, GrothendieckTopology.mem_over_iff,
      Sieve.overEquiv_functorPushforward_post]
    exact F.functorPushforward_mem_iff K J

end HodgeAtoms.Stack
