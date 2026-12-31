module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_chart_identity_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_chart_equivalence
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.frame_coefficient
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.geometric_morphism.api
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- The normalized module comparison evaluates to the original section
on the identity pair of postcomposition by a representable étale map. -/
theorem markedGlobalPairEvaluation {X Y : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (r : StackInGroupoids.Hom Y X) (hr : IsRepresentableWith (HoldsViaSome @Etale) r) :
    let F := etalePostcompFunctor (X := X) (Y := Y) r hr
    let K := sectionPairFunctor r hX hY
    let J := etaleTopology X.toSchPseudofunctor
    let I := etaleTopology Y.toSchPseudofunctor
    let φ := inducedEtaleRingedToposMorphism r hX hY
    let R := structureSheafCommRing X.toSchPseudofunctor
    let S := structureSheafCommRing Y.toSchPseudofunctor
    ∀ [F.IsContinuous I J] (p₀ : ∀ A, (K.obj (F.obj A)).obj.obj (op A)),
    (∀ A, etalePostcompSectionPairToHom hX hY r hr (p₀ A) = 𝟙 (F.obj A)) →
    ∀ ε : φ.geometric.L ≅ F.sheafPushforwardContinuous (Type 1) I J,
      (∀ (M : Sheaf J (Type 1)) (A : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
        (x : M.obj.obj (op (F.obj A))),
        (ε.inv.app M).hom.app (op A) x =
          ((φ.geometric.adj.unit.app M).hom.app (op (F.obj A)) x).hom.app (op A) (p₀ A)) →
    ∀ σ : F.op ⋙ R.obj ≅ S.obj,
    let G := SheafOfModules.pushforward.{1} (F := F) (R := ringCatSheaf R) (S := ringCatSheaf S)
      ⟨Functor.whiskerRight σ.inv (forget₂ CommRingCat RingCat.{1})⟩
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{1})
    ∀ (M : SheafOfModules.{1} (ringCatSheaf R)) (γ : (modulePullback R S φ).obj M ⟶ G.obj M),
      HEq (modulePullbackMateOnTypes φ M (G.obj M) γ)
        (φ.geometric.adj.homEquiv (U.obj M) _ (ε.hom.app (U.obj M))) →
      ∀ A : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
      let T : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
        ⟨A.V,A.v.vcomp r,compositionRepresentableEtale A.v r A.isEtale hr⟩
      ∀ x : M.val.obj (op T),
        HEq (γ.val.app (op A) (etaleSectionPullbackPub r hX hY M T A
          ⟨𝟙 A.V, identityPairCell A.V T.v⟩ x)) x := by
  intro F K J I φ R S hF p₀ hp ε hε σ G U M γ hγ A T x
  apply heq_of_eq
  let s : (sectionPairPresheaf r (F.obj A) hX hY).obj (op A) :=
    ⟨𝟙 A.V, identityPairCell A.V (F.obj A).v⟩
  have hs : p₀ A = s := by
    let t : (F.obj A ⟶ F.obj A) → (sectionPairPresheaf r (F.obj A) hX hY).obj (op A) :=
      fun a => ⟨a.φ, a.iso.symm⟩
    refine (congrArg t (hp A)).trans ?_
    refine sectionPair_ext_app r hX hY (F.obj A) A (s₁ := t (𝟙 (F.obj A))) (s₂ := s) rfl ?_
    intro T y
    exact (identityPairCell_app A.V (F.obj A).v T y).symm
  refine (etaleSection_mateOnTypes r hX hY M (G.obj M) γ (F.obj A) A s x).symm.trans ?_
  rw [← hs, eq_of_heq hγ, Adjunction.homEquiv_unit]
  have he := congrArg (fun a => a.hom.app (op A) x) (ε.inv_hom_id_app (U.obj M))
  change (ε.hom.app (U.obj M)).hom.app (op A) ((ε.inv.app (U.obj M)).hom.app (op A) x) = x at he
  rw [hε] at he
  exact he

end HodgeAtoms.Stack
