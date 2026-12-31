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
public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- The chosen inverse image transports scalars by the canonical comparison of sheafifications. -/
theorem markedEtaleRingSections {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (e : Bicategory.Equivalence Y.toSchPseudofunctor X.toSchPseudofunctor)
    (hg : IsRepresentableWith (HoldsViaSome @Etale) e.hom) :
    let F := etalePostcompFunctor (X := X) (Y := Y) e.hom hg
    let K := sectionPairFunctor e.hom hX hY
    let J := etaleTopology X.toSchPseudofunctor
    let I := etaleTopology Y.toSchPseudofunctor
    let φ := inducedEtaleRingedToposMorphism e.hom hX hY
    ∀ [F.IsContinuous I J] (p₀ : ∀ A, (K.obj (F.obj A)).obj.obj (op A)),
    (∀ A, etalePostcompSectionPairToHom hX hY e.hom hg (p₀ A) = 𝟙 (F.obj A)) →
    ∀ (ε : φ.geometric.L ≅ F.sheafPushforwardContinuous (Type (u+1)) I J),
      (∀ (M : Sheaf J (Type (u+1))) (A : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
        (x : M.obj.obj (op (F.obj A))),
        (ε.inv.app M).hom.app (op A) x =
          ((φ.geometric.adj.unit.app M).hom.app (op (F.obj A)) x).hom.app (op A) (p₀ A)) →
    let R := structureSheafCommRing X.toSchPseudofunctor
    let S := structureSheafCommRing Y.toSchPseudofunctor
    let V := sheafCompose J (forget CommRingCat.{u+1})
    ∃ a : F.op ⋙ R.obj ≅ S.obj, ∀ W z, φ.structureMap.hom.app W z =
      a.hom.app W ((ε.hom.app (V.obj R)).hom.app W z) := by
  intro F K J I φ hF p₀ hp₀ ε hε R S V
  have hXsheaf : Presheaf.IsSheaf J (structurePresheaf X.toSchPseudofunctor) :=
    Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat)
      (structurePresheaf_isSheaf X)
  have hYsheaf : Presheaf.IsSheaf I (structurePresheaf Y.toSchPseudofunctor) :=
    Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat)
      (structurePresheaf_isSheaf Y)
  let a : F.op ⋙ R.obj ≅ S.obj :=
    Functor.isoWhiskerLeft F.op (isoSheafify J hXsheaf).symm ≪≫ isoSheafify I hYsheaf
  obtain ⟨d,p,hp,hd,ht⟩ := markedEtalePointTranspose hX hY e hg
  have heq (A) : p A = p₀ A := by
    obtain ⟨j,hj⟩ := markedEtalePairs hX hY e.hom hg
    apply ((j.app (F.obj A)).app (op A)).toEquiv.injective
    exact (hj _ _ _).trans ((hp A).trans ((hp₀ A).symm.trans (hj _ _ _).symm))
  let U := sheafCompose I (forget CommRingCat.{u+1})
  refine ⟨a,?_⟩
  rintro ⟨A⟩ z
  let y := (ε.hom.app (V.obj R)).hom.app (op A) z
  have h0 := congrArg (fun m : φ.geometric.L.obj (V.obj R) ⟶ φ.geometric.L.obj (V.obj R) => m.hom)
    (ε.hom_inv_id_app (V.obj R))
  have hz₀ := ConcreteCategory.congr_hom (NatTrans.congr_app h0 (op A)) z
  have hz : (ε.inv.app (V.obj R)).hom.app (op A) y = z := hz₀
  let b := (isoSheafify J hXsheaf).app (op (F.obj A))
  let t := b.inv y
  have hy : b.hom t = y := ConcreteCategory.congr_hom b.inv_hom_id y
  change φ.structureMap.hom.app (op A) z = a.hom.app (op A) y
  refine (congrArg (φ.structureMap.hom.app (op A)) hz.symm).trans ?_
  refine (markedGlobalEtaleTranspose hX hY e hg p₀ hp₀ ε hε (V.obj R) (U.obj S)
    (U.map φ.structureMap) A y).trans ?_
  rw [← heq A]
  refine (hd (U.obj S) A ((φ.geometric.adj.homEquiv (V.obj R) (U.obj S) (U.map φ.structureMap)).hom.app (op (F.obj A)) y)).symm.trans ?_
  have ht' := ht A t
  rw [← hy]
  refine ht'.trans ?_
  rw [hy]
  rfl

end HodgeAtoms.Stack
