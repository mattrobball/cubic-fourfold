module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.presentation_forget_iso
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.presentation_forget_iso
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_of_fibred_functor

/-! # Base projection of `stackActionQuotientSlicePresentationForgetIso` -/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- The inverse of `stackActionQuotientSlicePresentationForgetIso` maps on the base scheme to
the presentation's `eqToHom` identification. -/
theorem stackActionQuotientSlicePresentationForgetIso_inv_base {S : Scheme.{u}}
    (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (x : (stackActionQuotientSlicePresentation G X A).1.CoGrothendieck) :
    (Pseudofunctor.CoGrothendieck.forget (quotientSlice G.X (Over.mk (𝟙 S)))).map
      ((stackActionQuotientSlicePresentationForgetIso G X A).inv.app x) =
      eqToHom (Functor.congr_obj (stackActionQuotientSlicePresentation G X A).2.property x) := by
  let P := stackActionQuotientSlicePresentation G X A
  let BGSlice := quotientSlice G.X (Over.mk (𝟙 S))
  have groupoid : ∀ U : (Over S)ᵒᵖ, IsGroupoid (BGSlice.obj ⟨U⟩) := fun U => by
    change IsGroupoid (QuotientStackObj G.X (Over.mk (𝟙 S)) U.unop)
    infer_instance
  let fFX := P.2.val.functor ⋙ Pseudofunctor.CoGrothendieck.forget _
  let overFX : fFX ⋙ Pseudofunctor.CoGrothendieck.forget BGSlice ≅
      Pseudofunctor.CoGrothendieck.forget P.1 := eqToIso P.2.property
  have hhom :
      (Pseudofunctor.CoGrothendieck.forget BGSlice).map
          ((stackActionQuotientSlicePresentationForgetIso G X A).hom.app x) ≫
        eqToHom (Functor.congr_obj (stackActionQuotientSlicePresentation G X A).2.property x) =
      𝟙 x.base := by
    have h := strongTransOfFibredFunctorIso_base groupoid fFX overFX x
    rw [show overFX.hom.app x =
      eqToHom (Functor.congr_obj (stackActionQuotientSlicePresentation G X A).2.property x) from
        CategoryTheory.eqToHom_app (stackActionQuotientSlicePresentation G X A).2.property x] at h
    exact h
  have hcomp :
      (Pseudofunctor.CoGrothendieck.forget BGSlice).map
          ((stackActionQuotientSlicePresentationForgetIso G X A).hom.app x) ≫
        (Pseudofunctor.CoGrothendieck.forget BGSlice).map
          ((stackActionQuotientSlicePresentationForgetIso G X A).inv.app x) = 𝟙 x.base := by
    rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
    rfl
  have : IsIso ((Pseudofunctor.CoGrothendieck.forget BGSlice).map
      ((stackActionQuotientSlicePresentationForgetIso G X A).hom.app x)) := by
    have : IsIso ((stackActionQuotientSlicePresentationForgetIso G X A).hom.app x) := inferInstance
    infer_instance
  exact (cancel_epi ((Pseudofunctor.CoGrothendieck.forget BGSlice).map
    ((stackActionQuotientSlicePresentationForgetIso G X A).hom.app x))).mp
    (hcomp.trans hhom.symm)

end HodgeAtoms.Stack
