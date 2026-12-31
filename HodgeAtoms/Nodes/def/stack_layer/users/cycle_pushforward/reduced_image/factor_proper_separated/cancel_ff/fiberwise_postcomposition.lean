module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated.cancel_ff.fiberwise_postcomposition_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated.cancel_ff.fiberwise_postcomposition_functor.api
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Postcomposition with a fully faithful transformation induces a strong transformation of
the corresponding two-fibre-product pseudofunctors. -/
@[blueprint "reduced_image.factor_proper_separated.cancel_ff.fiberwise_postcomposition"]
theorem twoFibreProduct_postcomposition_strongTrans
    {F G H : SchPseudofunctor.{u}} (δ : F ⟶ G) (g : G ⟶ H)
    (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor.StrongTrans G) :
    ∃ η : TauCeti.Stack.twoFiberProduct.{u + 1, u} δ t ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} (δ ≫ g) (t ≫ g),
      ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
        η.app b = (twoFibreProductPostcompositionFunctor δ g t b).toCatHom := by
  refine ⟨TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (δ ≫ g) (t ≫ g)
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} δ t)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} δ t)
    (Iso.trans (Bicategory.associator _ _ _).symm
      (Iso.trans (Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} δ t) g)
        (Bicategory.associator _ _ _))), ?_⟩
  intro b
  have hApp : ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (δ ≫ g) (t ≫ g)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} δ t)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} δ t)
      (Iso.trans (Bicategory.associator _ _ _).symm
        (Iso.trans (Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} δ t) g)
          (Bicategory.associator _ _ _)))).app b).toFunctor =
    (TauCeti.Stack.twoFiberProduct.liftApp.{u + 1, u} (δ ≫ g) (t ≫ g)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} δ t)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} δ t)
      (Iso.trans (Bicategory.associator _ _ _).symm
        (Iso.trans (Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} δ t) g)
          (Bicategory.associator _ _ _))) b) := rfl
  apply Cat.Hom.ext
  simp only [Functor.toCatHom_toFunctor, hApp]
  refine CategoryTheory.Functor.ext (fun x => ?_) ?_
  · have hL : (TauCeti.Stack.twoFiberProduct.liftApp.{u + 1, u} (δ ≫ g) (t ≫ g)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} δ t)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} δ t)
        (Iso.trans (Bicategory.associator _ _ _).symm
          (Iso.trans (Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} δ t) g)
            (Bicategory.associator _ _ _))) b).obj x =
        ⟨x.fst, x.snd, TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} (δ ≫ g) (t ≫ g)
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} δ t)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} δ t)
          (Iso.trans (Bicategory.associator _ _ _).symm
            (Iso.trans (Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} δ t) g)
              (Bicategory.associator _ _ _))) b x⟩ := rfl
    have hR := twoFibreProductPostcompositionFunctor_obj δ g t b x
    rw [hL, hR]
    congr 1
    apply Iso.ext
    simp only [TauCeti.Stack.twoFiberProduct.liftIso_hom]
    simp
    change (g.app b).toFunctor.map ((((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} δ t).hom.as.app b).toNatTrans).app x) =
      (g.app b).toFunctor.map x.iso.hom
    rw [TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
    rfl
  · intro X Y f
    have hLfst : ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} δ t).app b).toFunctor.map f = f.fst := rfl
    have hLsnd : ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} δ t).app b).toFunctor.map f = f.snd := rfl
    have hRf := twoFibreProductPostcompositionFunctor_map_fst δ g t b f
    have hRs := twoFibreProductPostcompositionFunctor_map_snd δ g t b f
    have hEqFst : ∀ {A B : CategoricalPullback ((δ ≫ g).app b).toFunctor ((t ≫ g).app b).toFunctor}
        (h : A = B), (eqToHom h).fst = eqToHom (congrArg CategoricalPullback.fst h) := by
      intro A B h
      cases h
      rfl
    have hEqSnd : ∀ {A B : CategoricalPullback ((δ ≫ g).app b).toFunctor ((t ≫ g).app b).toFunctor}
        (h : A = B), (eqToHom h).snd = eqToHom (congrArg CategoricalPullback.snd h) := by
      intro A B h
      cases h
      rfl
    apply CategoricalPullback.hom_ext
    · simp only [TauCeti.Stack.twoFiberProduct.liftApp_map_fst, CategoricalPullback.comp_fst,
        hEqFst, hRf, hLfst]
      simp
      exact (conj_eqToHom_iff_heq f.fst f.fst rfl rfl).mpr HEq.rfl
    · simp only [TauCeti.Stack.twoFiberProduct.liftApp_map_snd, CategoricalPullback.comp_snd,
        hEqSnd, hRs, hLsnd]
      simp
      exact (conj_eqToHom_iff_heq f.snd f.snd rfl rfl).mpr HEq.rfl

end HodgeAtoms.Stack
