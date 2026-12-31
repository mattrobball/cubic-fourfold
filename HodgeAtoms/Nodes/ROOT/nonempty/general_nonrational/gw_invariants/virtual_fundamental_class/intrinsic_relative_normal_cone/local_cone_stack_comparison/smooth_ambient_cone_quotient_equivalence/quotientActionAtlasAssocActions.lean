module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlas.component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasGeneric
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasAssocCore


import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasAssocBridge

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

lemma atlas_assoc_actions
    (m : ∀ (T : Scheme.{0}), Γ(T, ⊤) →
      (schemeStack S.H.left).toSchPseudofunctor.obj ⟨op T⟩ ⥤
        (schemeStack S.H.left).toSchPseudofunctor.obj ⟨op T⟩)
    (M : ∀ (T : Scheme.{0}), Γ(T, ⊤) →
      S.Z.X.toSchPseudofunctor.obj ⟨op T⟩ ⥤ S.Z.X.toSchPseudofunctor.obj ⟨op T⟩)
    (κ : ∀ (T : Over X) (r : Γ(T.left, ⊤)),
      S.fibFunctor T ⋙ M T.left r ≅ S.scaleQ T r ⋙ S.fibFunctor T)
    (θ : ∀ (T : Scheme.{0}) (r : Γ(T, ⊤)),
      m T r ⋙ (S.atlasTrans.app ⟨op T⟩).toFunctor ≅
        (S.atlasTrans.app ⟨op T⟩).toFunctor ⋙ M T r)
    (scaledPoint : ∀ (T : Over X) (r : Γ(T.left, ⊤)) (d : T ⟶ S.H),
    (m T.left r).obj
        (show (schemeStack S.H.left).toSchPseudofunctor.obj ⟨op T.left⟩ from ⟨⟨d.left⟩⟩) =
      ⟨⟨(S.scalePt T r d).left⟩⟩)
    (atlasTrans_scaledObj : ∀ (T : Over X) (r : Γ(T.left, ⊤)) (d : T ⟶ S.H),
    (S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj ((m T.left r).obj ⟨⟨d.left⟩⟩) =
      (S.fibFunctor T).obj (S.trivialQuotObj T (S.scalePt T r d)))
    (atlasActMod_app : ∀ (T : Over X) (r : Γ(T.left, ⊤)) (d : T ⟶ S.H)
    (c : (schemeStack S.H.left).toSchPseudofunctor.obj ⟨op T.left⟩) (hc : c = ⟨⟨d.left⟩⟩)
    (h₁ : (S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj ((m T.left r).obj c) =
      (S.fibFunctor T).obj (S.trivialQuotObj T (S.scalePt T r d)))
    (h₂ : (S.fibFunctor T).obj (S.trivialQuotObj T d) =
      (S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj c),
    (θ T.left r).hom.app c =
      eqToHom h₁ ≫ (S.fibFunctor T).map (S.trivialQuotObjScaleIso T r d).inv ≫
        (κ T r).inv.app (S.trivialQuotObj T d) ≫
        (M T.left r).map (eqToHom h₂))

    (T : Over X) (r t : Γ(T.left, ⊤)) (cOver : T ⟶ S.H)
    (α : M T.left (r * t) ⟶ M T.left t ⋙ M T.left r)
      (β : m T.left (r * t) ⟶ m T.left t ⋙ m T.left r)
    (hm : ∀ (x : S.Q.obj ⟨op T⟩), α.app ((S.fibFunctor T).obj x) ≫ (M T.left r).map ((κ T t).hom.app x) ≫ (κ T
        r).hom.app ((S.scaleQ T t).obj x) = (κ T (r * t)).hom.app x ≫ (S.fibFunctor T).map ((S.scaleQMulIso T r t).hom.app x)) :
      (θ T.left (r * t)).hom.app ⟨⟨cOver.left⟩⟩ ≫ α.app ((S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj ⟨⟨cOver.left⟩⟩) = (S.atlasTrans.app ⟨op
        T.left⟩).toFunctor.map (β.app ⟨⟨cOver.left⟩⟩) ≫ (θ T.left r).hom.app ((m T.left t).obj ⟨⟨cOver.left⟩⟩) ≫ (M T.left
        r).map ((θ T.left t).hom.app ⟨⟨cOver.left⟩⟩) := by
  let x := S.trivialQuotObj T cOver
  let s := S.scalePt T t cOver
  have ha : (S.fibFunctor T).obj x =
      (S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj ⟨⟨cOver.left⟩⟩ :=
    (S.atlasTrans_objOver T cOver).symm
  have hz := scaledPoint T t cOver
  have hb : (S.fibFunctor T).obj (S.trivialQuotObj T s) =
      (S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj
        ((m T.left t).obj ⟨⟨cOver.left⟩⟩) :=
    (atlasTrans_scaledObj T t cOver).symm
  have h1 := atlasTrans_scaledObj T (r * t) cOver
  have h3 : (S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj ((m T.left r).obj
        ((m T.left t).obj ⟨⟨cOver.left⟩⟩)) =
      (S.fibFunctor T).obj (S.trivialQuotObj T (S.scalePt T r s)) :=
    (congrArg (fun z => (S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj
      ((m T.left r).obj z)) hz).trans (atlasTrans_scaledObj T r s)
  exact S.atlas_assoc_core T r t cOver (m T.left r)
    (m T.left t) (m T.left (r * t))
    (M T.left r) (M T.left t)
    (M T.left (r * t))
    (κ T r) (κ T t) (κ T (r * t))
    α (hm x)
    (θ T.left r) (θ T.left t) (θ T.left (r * t))
    β ha hb h1 h3
    (atlasActMod_app T (r * t) cOver _ rfl h1 ha)
    (atlasActMod_app T r s _ hz h3 hb)
    (atlasActMod_app T t cOver _ rfl hb.symm ha)
    (congrArg (S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj
      (atom_obj_eq (β.app ⟨⟨cOver.left⟩⟩))) (map_point_hom _ _)

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
