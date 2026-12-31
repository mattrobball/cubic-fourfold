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
public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- The chart evaluation of the direct image respects the sheafification
of each global function on the unchanged underlying space. -/
theorem markedEtaleStructure {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (e : Bicategory.Equivalence Y.toSchPseudofunctor X.toSchPseudofunctor)
    (hg : IsRepresentableWith (HoldsViaSome @Etale) e.hom) :
    let F := etalePostcompFunctor (X := X) (Y := Y) e.hom hg
    let r := inducedEtaleGeometricMorphism e.hom hX hY
    let U := sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget CommRingCat.{u+1})
    let M := U.obj (structureSheafCommRing Y.toSchPseudofunctor)
    let ηX := toSheafify (etaleTopology X.toSchPseudofunctor) (structurePresheaf X.toSchPseudofunctor)
    let ηY := toSheafify (etaleTopology Y.toSchPseudofunctor) (structurePresheaf Y.toSchPseudofunctor)
    ∃ d : r.R ⋙ sheafToPresheaf _ (Type (u+1)) ⋙
        (Functor.whiskeringLeft _ _ _).obj F.op ≅ sheafToPresheaf _ (Type (u+1)),
      ∀ (A : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (s : globalFunctions A.V.obj), (d.hom.app M).app (op A)
        ((structureSheafRingMap e.hom hX hY).hom.app (op (F.obj A))
          (ηX.app (op (F.obj A)) ((eqToHom (etalePostcomp_structurePresheaf_obj e.hom hg A)).hom s))) = ηY.app (op A) s := by
  intro F r U M ηX ηY
  obtain ⟨d,p,hp,hd⟩ := markedEtaleDirect hX hY e hg
  refine ⟨d,fun A s => ?_⟩
  erw [structureSheafRingMap_toSheafify_app, hd, sectionwiseValue_hom_app_apply,
    markedEtalePairId hX hY e.hom hg A (p A) (hp A) s]

end HodgeAtoms.Stack
