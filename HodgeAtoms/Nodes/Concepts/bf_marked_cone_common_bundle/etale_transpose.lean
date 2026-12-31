module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.geometric_morphism.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.etale_direct
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.structure_sheaf_ring_map_toSheafify_app
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.sectionwise_value.api
import HodgeAtoms.Nodes.def.stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.etale_structure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism.api
public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- On underlying sets, evaluating the transposed structure map after
postcomposition preserves the sheafification of each function. -/
theorem markedEtaleTranspose {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (e : Bicategory.Equivalence Y.toSchPseudofunctor X.toSchPseudofunctor)
    (hg : IsRepresentableWith (HoldsViaSome @Etale) e.hom) :
    let F := etalePostcompFunctor (X := X) (Y := Y) e.hom hg
    let φ := inducedEtaleRingedToposMorphism e.hom hX hY
    let V := sheafCompose (etaleTopology X.toSchPseudofunctor) (forget CommRingCat.{u+1})
    let U := sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget CommRingCat.{u+1})
    let M := U.obj (structureSheafCommRing Y.toSchPseudofunctor)
    let β := φ.geometric.adj.homEquiv (V.obj (structureSheafCommRing X.toSchPseudofunctor)) M
      (U.map φ.structureMap)
    let ηX := toSheafify (etaleTopology X.toSchPseudofunctor) (structurePresheaf X.toSchPseudofunctor)
    let ηY := toSheafify (etaleTopology Y.toSchPseudofunctor) (structurePresheaf Y.toSchPseudofunctor)
    ∃ d : φ.geometric.R ⋙ sheafToPresheaf _ (Type (u+1)) ⋙
        (Functor.whiskeringLeft _ _ _).obj F.op ≅ sheafToPresheaf _ (Type (u+1)),
      ∀ (A : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (s : globalFunctions A.V.obj), (d.hom.app M).app (op A)
        (β.hom.app (op (F.obj A))
          (ηX.app (op (F.obj A)) ((eqToHom (etalePostcomp_structurePresheaf_obj e.hom hg A)).hom s))) = ηY.app (op A) s := by
  intro F φ V U M β ηX ηY
  obtain ⟨d,h⟩ := markedEtaleStructure hX hY e hg
  have hb : β = V.map (structureSheafRingMap e.hom hX hY) := by
    unfold β
    erw [← Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction_homEquiv_forget,
      inducedEtaleRingedToposMorphism_structureMap, Equiv.apply_symm_apply]
  rw [hb]
  exact ⟨d,h⟩

end HodgeAtoms.Stack
