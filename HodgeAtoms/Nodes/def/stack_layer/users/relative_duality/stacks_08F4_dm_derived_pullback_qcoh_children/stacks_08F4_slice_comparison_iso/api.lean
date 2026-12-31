module

public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_slice_comparison_iso
import all HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_slice_comparison_iso

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism

public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_covering_for_fu

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry

universe u

/-- The forward map of a section pair, transposed along sheafification, is the
Yoneda morphism of the value at the pair of the inverse representable
comparison. -/
theorem sectionPairForwardMap_homEquiv {X Y : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (s : (sectionPairPresheaf g U hX hY).obj (op V)) :
    ((sheafificationAdjunction (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).homEquiv
      (yoneda.obj V) _) (sectionPairForwardMap g hX hY U V s) =
    yonedaEquiv.symm ((@inverse_image_sheafified_representable
        (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) _ _
        (etaleTopology X.toSchPseudofunctor) (etaleTopology Y.toSchPseudofunctor)
        (sectionPairFunctor g hX hY)
        (etaleSite_hasPullbacks X.toSchPseudofunctor)
        (sectionPairFunctor_preservesPullbacks g hX hY)
        (sectionPairCoveringForFu g hX hY) U).inv.hom.app (op V) s) :=
  Equiv.apply_symm_apply _ _

end HodgeAtoms.Stack
