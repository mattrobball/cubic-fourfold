module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlas.component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasGeneric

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

lemma atlas_assoc_core (T : Over X) (r t : Γ(T.left, ⊤)) (cOver : T ⟶ S.H)
    (mr mt mrt : ((schemeStack S.H.left).toSchPseudofunctor.obj ⟨op T.left⟩) ⥤ ((schemeStack
        S.H.left).toSchPseudofunctor.obj ⟨op T.left⟩)) (Mr Mt Mrt : (S.Z.X.toSchPseudofunctor.obj ⟨op
        T.left⟩) ⥤ (S.Z.X.toSchPseudofunctor.obj ⟨op T.left⟩))
    (κr : (S.fibFunctor T) ⋙ Mr ≅ (S.scaleQ T r) ⋙ (S.fibFunctor T)) (κt : (S.fibFunctor T) ⋙ Mt ≅
        (S.scaleQ T t) ⋙ (S.fibFunctor T)) (κrt : (S.fibFunctor T) ⋙ Mrt ≅ (S.scaleQ T (r * t)) ⋙
        (S.fibFunctor T))
    (α : Mrt ⟶ Mt ⋙ Mr)
    (hα : α.app ((S.fibFunctor T).obj (S.trivialQuotObj T cOver)) ≫ Mr.map (κt.hom.app (S.trivialQuotObj T
        cOver)) ≫ κr.hom.app ((S.scaleQ T t).obj (S.trivialQuotObj T cOver)) =
      κrt.hom.app (S.trivialQuotObj T cOver) ≫ (S.fibFunctor T).map ((S.scaleQMulIso T r t).hom.app
        (S.trivialQuotObj T cOver)))
    (θr : mr ⋙ (S.atlasTrans.app ⟨op T.left⟩).toFunctor ≅ (S.atlasTrans.app ⟨op T.left⟩).toFunctor ⋙ Mr)
        (θt : mt ⋙ (S.atlasTrans.app ⟨op T.left⟩).toFunctor ≅ (S.atlasTrans.app ⟨op T.left⟩).toFunctor ⋙
        Mt) (θrt : mrt ⋙ (S.atlasTrans.app ⟨op T.left⟩).toFunctor ≅ (S.atlasTrans.app ⟨op
        T.left⟩).toFunctor ⋙ Mrt)
    (β : mrt ⟶ mt ⋙ mr)
    (ha : (S.fibFunctor T).obj (S.trivialQuotObj T cOver) = (S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj
        ⟨⟨cOver.left⟩⟩) (hb : (S.fibFunctor T).obj (S.trivialQuotObj T (S.scalePt T t cOver)) =
        (S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj (mt.obj ⟨⟨cOver.left⟩⟩))
    (h1 : (S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj (mrt.obj ⟨⟨cOver.left⟩⟩) = (S.fibFunctor T).obj
        (S.trivialQuotObj T (S.scalePt T (r * t) cOver))) (h3 : (S.atlasTrans.app ⟨op
        T.left⟩).toFunctor.obj (mr.obj (mt.obj ⟨⟨cOver.left⟩⟩)) = (S.fibFunctor T).obj (S.trivialQuotObj T
        (S.scalePt T r (S.scalePt T t cOver))))
    (hθrt : θrt.hom.app ⟨⟨cOver.left⟩⟩ =
      eqToHom h1 ≫ (S.fibFunctor T).map (S.trivialQuotObjScaleIso T (r * t) cOver).inv ≫ κrt.inv.app
        (S.trivialQuotObj T cOver) ≫ Mrt.map (eqToHom ha))
    (hθr : θr.hom.app (mt.obj ⟨⟨cOver.left⟩⟩) =
      eqToHom h3 ≫ (S.fibFunctor T).map (S.trivialQuotObjScaleIso T r (S.scalePt T t cOver)).inv ≫
        κr.inv.app (S.trivialQuotObj T (S.scalePt T t cOver)) ≫ Mr.map (eqToHom hb))
    (hθt : θt.hom.app ⟨⟨cOver.left⟩⟩ = eqToHom hb.symm ≫ (S.fibFunctor T).map (S.trivialQuotObjScaleIso T
        t cOver).inv ≫ κt.inv.app (S.trivialQuotObj T cOver) ≫ Mt.map (eqToHom ha))
    (hφ : (S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj (mrt.obj ⟨⟨cOver.left⟩⟩) = (S.atlasTrans.app ⟨op
        T.left⟩).toFunctor.obj (mr.obj (mt.obj ⟨⟨cOver.left⟩⟩)))
    (hβ : (S.atlasTrans.app ⟨op T.left⟩).toFunctor.map (β.app ⟨⟨cOver.left⟩⟩) = eqToHom hφ) :
    θrt.hom.app ⟨⟨cOver.left⟩⟩ ≫ α.app ((S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj ⟨⟨cOver.left⟩⟩) =
      (S.atlasTrans.app ⟨op T.left⟩).toFunctor.map (β.app ⟨⟨cOver.left⟩⟩) ≫ θr.hom.app (mt.obj
        ⟨⟨cOver.left⟩⟩) ≫ Mr.map (θt.hom.app ⟨⟨cOver.left⟩⟩) :=
  assoc_law (S.atlasTrans.app ⟨op T.left⟩).toFunctor mr mt mrt (S.fibFunctor T) Mr Mt Mrt (S.scaleQ T r)
        (S.scaleQ T t) (S.scaleQ T (r * t)) κr κt κrt α (S.trivialQuotObj T cOver) (S.trivialQuotObj T
        (S.scalePt T t cOver)) (S.trivialQuotObj T (S.scalePt T r (S.scalePt T t cOver)))
        (S.trivialQuotObj T (S.scalePt T (r * t) cOver)) ((S.scaleQMulIso T r t).hom.app (S.trivialQuotObj
        T cOver)) hα
    (S.trivialQuotObjScaleIso T t cOver) (S.trivialQuotObjScaleIso T r (S.scalePt T t cOver))
        (S.trivialQuotObjScaleIso T (r * t) cOver) (congrArg (S.trivialQuotObj T) (S.scale_mul T r t
        cOver))
    (S.trivialQuotObjScaleIso_mul T r t cOver) θr θt θrt β ⟨⟨cOver.left⟩⟩ ha hb h1 h3 hθrt hθr hθt hφ hβ

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
