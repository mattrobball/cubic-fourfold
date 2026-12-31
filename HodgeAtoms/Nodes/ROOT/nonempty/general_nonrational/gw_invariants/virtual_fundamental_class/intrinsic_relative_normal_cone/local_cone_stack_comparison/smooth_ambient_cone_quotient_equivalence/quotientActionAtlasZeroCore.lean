module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlas.component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasGeneric

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasZeroFactor

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones CategoricalPullback
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient


attribute [local instance] CategoryTheory.uliftCategory

namespace ConeQuotientSetup

attribute [local instance] instLocalSmallBridge

variable {X : Scheme.{0}} (S : ConeQuotientSetup X)

lemma atlas_zero_core (T : Over X) (cOver : T ⟶ S.H)
    (m : ((schemeStack S.H.left).toSchPseudofunctor.obj ⟨op T.left⟩) ⥤ ((schemeStack
        S.H.left).toSchPseudofunctor.obj ⟨op T.left⟩)) (M : (S.Z.X.toSchPseudofunctor.obj ⟨op T.left⟩) ⥤
        (S.Z.X.toSchPseudofunctor.obj ⟨op T.left⟩)) (sA : ((schemeStack X).toSchPseudofunctor.obj ⟨op
        T.left⟩) ⥤ ((schemeStack S.H.left).toSchPseudofunctor.obj ⟨op T.left⟩)) (sB : ((schemeStack
        X).toSchPseudofunctor.obj ⟨op T.left⟩) ⥤ (S.Z.X.toSchPseudofunctor.obj ⟨op T.left⟩))
    (κ : (S.fibFunctor T) ⋙ M ≅ (S.scaleQ T 0) ⋙ (S.fibFunctor T)) (ζ : M ⟶ (S.Z.toBase.app ⟨op
        T.left⟩).toFunctor ⋙ sB)
    (hζ : ∀ e : (S.fibFunctor T).obj (S.zeroQuotObj T) = ((S.Z.toBase.app ⟨op T.left⟩).toFunctor ⋙ sB).obj
        ((S.fibFunctor T).obj (S.trivialQuotObj T cOver)),
      ζ.app ((S.fibFunctor T).obj (S.trivialQuotObj T cOver)) = κ.hom.app (S.trivialQuotObj T cOver) ≫
        (S.fibFunctor T).map ((S.scaleQZeroIso T).hom.app (S.trivialQuotObj T cOver)) ≫ eqToHom e)
    (θ : m ⋙ (S.atlasTrans.app ⟨op T.left⟩).toFunctor ≅ (S.atlasTrans.app ⟨op T.left⟩).toFunctor ⋙ M) (za
        : m ⟶ ((schemeStackMap S.H.hom).app ⟨op T.left⟩).toFunctor ⋙ sA)
    (W : sA ⋙ (S.atlasTrans.app ⟨op T.left⟩).toFunctor ⟶ sB)
    (hW : ∀ a : T.left ⟶ X, ∃ h, W.app ⟨⟨a⟩⟩ = eqToHom h)
    (ha : (S.fibFunctor T).obj (S.trivialQuotObj T cOver) = (S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj
        ⟨⟨cOver.left⟩⟩) (hw : (S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj (m.obj ⟨⟨cOver.left⟩⟩) =
        (S.fibFunctor T).obj (S.trivialQuotObj T (S.scalePt T 0 cOver)))
    (hθ : θ.hom.app ⟨⟨cOver.left⟩⟩ = eqToHom hw ≫ (S.fibFunctor T).map (S.trivialQuotObjScaleIso T 0
        cOver).inv ≫ κ.inv.app (S.trivialQuotObj T cOver) ≫ M.map (eqToHom ha)) :
    (S.atlasTrans.app ⟨op T.left⟩).toFunctor.map (za.app ⟨⟨cOver.left⟩⟩) ≫ W.app (((schemeStackMap
        S.H.hom).app ⟨op T.left⟩).toFunctor.obj ⟨⟨cOver.left⟩⟩) =
      θ.hom.app ⟨⟨cOver.left⟩⟩ ≫ ζ.app ((S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj ⟨⟨cOver.left⟩⟩) ≫
        sB.map ((S.atlasOverX.hom.as.app ⟨op T.left⟩).toNatTrans.app ⟨⟨cOver.left⟩⟩) := by
  have hw' : ∀ b : ((schemeStack X).toSchPseudofunctor.obj ⟨op T.left⟩), ∃ h, W.app b = eqToHom h := by
    rintro ⟨⟨a⟩⟩
    exact hW a
  obtain ⟨h₂, hw₂⟩ := hw' (((schemeStackMap S.H.hom).app ⟨op T.left⟩).toFunctor.obj ⟨⟨cOver.left⟩⟩)
  have h₁ := congrArg (S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj (atom_obj_eq (za.app ⟨⟨cOver.left⟩⟩))
  have h₄ := congrArg sB.obj (atom_obj_eq ((S.atlasOverX.hom.as.app ⟨op T.left⟩).toNatTrans.app
        ⟨⟨cOver.left⟩⟩))
  have h := h₁.trans (h₂.trans h₄.symm)
  have hzy := congrArg (S.trivialQuotObj T) (S.scale_zero T cOver).symm
  have e := (congrArg (S.fibFunctor T).obj hzy).trans (hw.symm.trans
    (h.trans (congrArg ((S.Z.toBase.app ⟨op T.left⟩).toFunctor ⋙ sB).obj ha.symm)))
  have hf := S.atlas_zero_factor T cOver M ((S.Z.toBase.app ⟨op T.left⟩).toFunctor ⋙ sB) κ ζ e (hζ e) ha
        hw (θ.hom.app ⟨⟨cOver.left⟩⟩) hθ h
  have hl := (congrArg₂ (· ≫ ·) (map_point_hom (S.atlasTrans.app ⟨op T.left⟩).toFunctor (za.app
        ⟨⟨cOver.left⟩⟩)) hw₂).trans (eqToHom_trans h₁ h₂)
  have hr := (congrArg₂ (· ≫ ·) hf (map_point_hom sB ((S.atlasOverX.hom.as.app ⟨op T.left⟩).toNatTrans.app
        ⟨⟨cOver.left⟩⟩))).trans (eqToHom_trans h h₄)
  exact hl.trans (hr.symm.trans (Category.assoc _ _ _))

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
