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
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_structure
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import TauCeti.CategoryTheory.ConcreteCategory.Basic
public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- Any section on a postcomposed chart is the sheafification of a
function on the original chart. On the two stored charts the functions
have the same value at the identity. -/
theorem markedChartEvaluation {X Y : StackInGroupoids.{0}}
    (g : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    (A : SchemeChartEtaleObjectData Y.toSchPseudofunctor) :
    let F := etalePostcompFunctor g hg
    let η := toSheafify (etaleTopology X.toSchPseudofunctor) (structurePresheaf X.toSchPseudofunctor)
    ∀ (c : (F.obj A.object).V ≅ Spaces.AlgSpace.ofScheme.obj A.U), HEq c A.chart →
    ∀ (B : SchemeChartEtaleObjectData X.toSchPseudofunctor),
    B = ⟨F.obj A.object,A.U,c⟩ →
    ∀ z : (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op (F.obj A.object)),
    ∃ (s : globalFunctions A.object.V.obj) (t : globalFunctions B.object.V.obj),
      z = η.app (op (F.obj A.object))
        ((eqToHom (etalePostcomp_structurePresheaf_obj g hg A.object)).hom s) ∧
      HEq (η.app (op B.object) t) z ∧
      HEq (ULift.up.{1} (t.1 (Functor.elementsMk B.object.V.obj (op B.U)
              (B.chart.inv.hom.app (op B.U) (𝟙 B.U)))))
        (ULift.up.{1} (s.1 (Functor.elementsMk A.object.V.obj (op A.U)
              (A.chart.inv.hom.app (op A.U) (𝟙 A.U))))) := by
  intro F η c hc B hB z
  subst B
  let J := etaleTopology X.toSchPseudofunctor
  have hs : Presheaf.IsSheaf J (structurePresheaf X.toSchPseudofunctor) :=
    Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat)
      (structurePresheaf_isSheaf X)
  let V := op (F.obj A.object)
  let t : globalFunctions (F.obj A.object).V.obj := (isoSheafify J hs).inv.app V z
  let h := etalePostcomp_structurePresheaf_obj g hg A.object
  let s : globalFunctions A.object.V.obj := (eqToHom h.symm).hom t
  have ht : η.app V t = z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (isoSheafify J hs).inv_hom_id V) z
  have he : (eqToHom h).hom s = t := ConcreteCategory.congr_hom
    (show eqToHom h.symm ≫ eqToHom h = 𝟙 _ by simp) t
  refine ⟨s,t,?_,heq_of_eq ht,?_⟩
  · rw [he]
    exact ht.symm
  have hst : HEq s t := TauCeti.eqToHom_apply_heq h.symm t
  have aux : ∀ (V W : Spaces.AlgSpace.{0}) (i : V ≅ Spaces.AlgSpace.ofScheme.obj A.U)
      (j : W ≅ Spaces.AlgSpace.ofScheme.obj A.U) (t : globalFunctions V.obj)
      (s : globalFunctions W.obj), V = W → HEq i j → HEq s t →
        HEq (ULift.up.{1} (t.1 (Functor.elementsMk V.obj (op A.U)
          (i.inv.hom.app (op A.U) (𝟙 A.U)))))
          (ULift.up.{1} (s.1 (Functor.elementsMk W.obj (op A.U)
          (j.inv.hom.app (op A.U) (𝟙 A.U))))) := by
    rintro V W i j t s rfl hi ht
    rw [eq_of_heq hi,eq_of_heq ht]
  exact aux _ _ c A.chart t s (etalePostcompFunctor_obj_underlying g hg A.object) hc hst

end HodgeAtoms.Stack
