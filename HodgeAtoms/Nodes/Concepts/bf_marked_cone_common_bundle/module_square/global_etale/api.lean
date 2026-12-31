module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.geometric_morphism.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_normalizations
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism.api
public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
@[blueprint "HodgeAtoms.Stack.markedGlobalEtale"]
theorem markedGlobalEtale {X Y : StackInGroupoids.{u}}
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
    ∃ ε : φ.geometric.L ≅ F.sheafPushforwardContinuous (Type (u+1)) I J,
      ∀ (M : Sheaf J (Type (u+1))) (A : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
        (x : M.obj.obj (op (F.obj A))),
        (ε.inv.app M).hom.app (op A) x =
          ((φ.geometric.adj.unit.app M).hom.app (op (F.obj A)) x).hom.app (op A) (p₀ A) := by
  intro F K J I φ hF p₀ hp₀
  obtain ⟨d,p,hp,hd⟩ := markedEtaleDirect hX hY e hg
  have heq (A) : p A = p₀ A := by
    obtain ⟨j,hj⟩ := markedEtalePairs hX hY e.hom hg
    apply ((j.app (F.obj A)).app (op A)).toEquiv.injective
    exact (hj _ _ _).trans ((hp A).trans ((hp₀ A).symm.trans (hj _ _ _).symm))
  let P := F.sheafPushforwardContinuous (Type (u+1)) I J
  let U := sheafToPresheaf I (Type (u+1))
  let V := sheafToPresheaf J (Type (u+1))
  let W := (Functor.whiskeringLeft _ _ (Type (u+1))).obj F.op
  have : F.IsEquivalence := markedEtaleEquivalence (X := X) (Y := Y) e hg
  have : (P ⋙ U).Full := show (V ⋙ W).Full from inferInstance
  have : (P ⋙ U).Faithful := show (V ⋙ W).Faithful from inferInstance
  have : P.Full := Functor.Full.of_comp_faithful P U
  have : P.Faithful := Functor.Faithful.of_comp P U
  let c : φ.geometric.R ⋙ P ≅ 𝟭 _ :=
    NatIso.ofComponents (fun M => {
      hom := ⟨d.hom.app M⟩
      inv := ⟨d.inv.app M⟩
      hom_inv_id := by apply U.map_injective; exact d.hom_inv_id_app M
      inv_hom_id := by apply U.map_injective; exact d.inv_hom_id_app M
    }) (by intro M N f; apply U.map_injective; exact d.hom.naturality f)
  have : P.EssSurj := ⟨fun M => ⟨_, ⟨c.app M⟩⟩⟩
  have : P.IsEquivalence := {}
  have : (φ.geometric.R ⋙ P).IsEquivalence := Functor.isEquivalence_of_iso c.symm
  have : φ.geometric.R.IsEquivalence := Functor.isEquivalence_of_comp_right _ P
  have : φ.geometric.L.IsEquivalence := φ.geometric.adj.isEquivalence_left_of_isEquivalence_right
  let a : P ≅ φ.geometric.L :=
    P.leftUnitor.symm ≪≫ Functor.isoWhiskerRight (asIso φ.geometric.adj.unit) P ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ c ≪≫ φ.geometric.L.rightUnitor
  refine ⟨a.symm, fun M A x => ?_⟩
  rw [← heq A]
  exact hd _ A _

end HodgeAtoms.Stack
