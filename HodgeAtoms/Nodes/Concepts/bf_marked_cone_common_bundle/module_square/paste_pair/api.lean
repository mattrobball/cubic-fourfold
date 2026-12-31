module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_chart_identity_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_chart_equivalence
public section
open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
universe u
attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- The identity section pairs at two successive postcompositions paste
to the identity pair, with the associator on the chart map. -/
theorem markedPastedIdentityPair {X Y Z : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (r : StackInGroupoids.Hom Y X) (l : StackInGroupoids.Hom Z Y)
    (hr : IsRepresentableWith (HoldsViaSome @Etale) r)
    (hl : IsRepresentableWith (HoldsViaSome @Etale) l)
    (Q : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor) :
    let W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
      ⟨Q.V, Q.v.vcomp l, compositionRepresentableEtale Q.v l Q.isEtale hl⟩
    let V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
      ⟨Q.V, W.v.vcomp r, compositionRepresentableEtale W.v r W.isEtale hr⟩
    let s : (sectionPairPresheaf r V hX hY).obj (op W) := ⟨𝟙 Q.V, identityPairCell Q.V V.v⟩
    let t : (sectionPairPresheaf l W hY hZ).obj (op Q) := ⟨𝟙 Q.V, identityPairCell Q.V W.v⟩
    etaleCompositeSectionPair r l hX hY hZ V W Q s t =
      ⟨𝟙 Q.V, identityPairCell Q.V V.v ≪≫ (Bicategory.associator (B := SchPseudofunctor.{u}) Q.v l r)⟩ := by
  intro W V s t
  refine sectionPair_ext_app _ _ _ _ _ (Category.id_comp (𝟙 Q.V)) fun T x => ?_
  refine (heq_of_eq (etaleCompositeSectionPair_snd_app r l hX hY hZ V W Q s t T
    (ULift.up (Discrete.mk x)))).trans ?_
  apply heq_of_eq
  have hW := eq_of_heq (identityPairCell_app Q.V W.v T x)
  change ((identityPairCell Q.V V.v).hom.as.app T).toNatTrans.app (ULift.up (Discrete.mk x)) ≫
    (r.app T).toFunctor.map (((identityPairCell Q.V W.v).hom.as.app T).toNatTrans.app (ULift.up (Discrete.mk x))) = _
  erw [hW, (r.app T).toFunctor.map_id]
  rfl

end HodgeAtoms.Stack
