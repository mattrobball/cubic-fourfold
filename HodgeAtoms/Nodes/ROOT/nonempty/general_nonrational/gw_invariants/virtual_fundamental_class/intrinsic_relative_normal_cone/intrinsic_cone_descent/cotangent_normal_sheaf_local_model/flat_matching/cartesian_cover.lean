module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.equivalence_representable
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
public section
namespace HodgeAtoms.Stack
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
universe u
set_option backward.isDefEq.respectTransparency false in
theorem etaleCover_of_isTwoCartesian
    {X : StackInGroupoids.{u}} {U V P : Scheme.{u}}
    (g : X.toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor)
    (b : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor)
    (a : (schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (k : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor)
    (e : k ≫ b ≅ a ≫ g)
    (h : IsTwoCartesian (A := schemeStack V) (B := X) (C := schemeStack U)
      (D := schemeStack P) a k g b) :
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
  refine ⟨r, TauCeti.Stack.twoFiberProduct.liftCompFst g b a k c,
    TauCeti.Stack.twoFiberProduct.liftCompSnd g b a k c, ?_, ?_, ?_⟩
  · apply Iso.ext
    exact (subsingleton_strongTrans_hom_schemeStack (C := V) (T := P) _ _).elim _ _
  · exact isRepresentableWith_holdsViaSome_of_app_isEquivalence
      (schemeStack V).isGroupoid (twoFibreProductStack g b).isGroupoid r hc
      @Etale (fun T => by infer_instance)
  · exact isRepresentableWith_holdsViaSome_of_app_isEquivalence
      (schemeStack V).isGroupoid (twoFibreProductStack g b).isGroupoid r hc
      @Surjective (fun T => by infer_instance)

end HodgeAtoms.Stack
