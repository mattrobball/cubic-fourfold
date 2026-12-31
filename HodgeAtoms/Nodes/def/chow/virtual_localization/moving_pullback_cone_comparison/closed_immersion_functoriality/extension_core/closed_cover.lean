module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.lifted_cell_whisker
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.equivalence_representable
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
public section
namespace HodgeAtoms.Stack
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
universe u
set_option backward.isDefEq.respectTransparency false in
theorem etaleCover_of_closedCartesian
    {X P : StackInGroupoids.{u}} {U V : Scheme.{u}}
    (g : X.toSchPseudofunctor ⟶ P.toSchPseudofunctor)
    (hg : HodgeAtoms.Stack.IsClosedImmersion g)
    (b : (schemeStack U).toSchPseudofunctor ⟶ P.toSchPseudofunctor)
    (a : (schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (k : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor)
    (e : k ≫ b ≅ a ≫ g)
    (h : IsTwoCartesian (A := schemeStack V) (B := X) (C := schemeStack U)
      (D := P) a k g b) :
    ∃ (r : (schemeStack V).toSchPseudofunctor ⟶ (twoFibreProductStack g b).toSchPseudofunctor)
      (ex : r ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g b ≅ a)
      (es : r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g b ≅ k),
      Bicategory.whiskerRightIso ex g ≪≫ e.symm =
        Bicategory.associator r (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g b) g ≪≫
          Bicategory.whiskerLeftIso r (twoFibreProductComm.{u, u + 1} g b) ≪≫
            (Bicategory.associator r (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g b) b).symm ≪≫
              Bicategory.whiskerRightIso es b ∧
      IsRepresentableWith (HoldsViaSome @Etale) r ∧
      IsRepresentableWith (HoldsViaSome @Surjective) r := by
  obtain ⟨c, hc⟩ := h.exists_lift_isEquivalence
  let r := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} g b a k c
  let es := TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} g b a k c
  let δ := Bicategory.associator r (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g b) g ≪≫
    Bicategory.whiskerLeftIso r (twoFibreProductComm.{u, u + 1} g b) ≪≫
    (Bicategory.associator r (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g b) b).symm ≪≫
    Bicategory.whiskerRightIso es b
  obtain ⟨ex, hex⟩ := exists_whiskerRightIso_eq_of_fullyFaithful (l := g)
    (fun T => (isClosedImmersion_fibrewise_fullyFaithful g hg T.as.unop).2)
    (fun T => (isClosedImmersion_fibrewise_fullyFaithful g hg T.as.unop).1) (δ ≪≫ e)
  refine ⟨r, ex, es, ?_, ?_, ?_⟩
  · rw [hex]
    apply Iso.ext
    change (δ.hom ≫ e.hom) ≫ e.inv = δ.hom
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · exact isRepresentableWith_holdsViaSome_of_app_isEquivalence
      (schemeStack V).isGroupoid (twoFibreProductStack g b).isGroupoid r hc
      @Etale (fun T => by infer_instance)
  · exact isRepresentableWith_holdsViaSome_of_app_isEquivalence
      (schemeStack V).isGroupoid (twoFibreProductStack g b).isGroupoid r hc
      @Surjective (fun T => by infer_instance)

end HodgeAtoms.Stack
