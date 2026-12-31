module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlas.component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasGeneric

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.fibOverMap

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

lemma atlas_natural_core {T T' : Over X} (f : T' ⟶ T) (r : Γ(T.left, ⊤)) (cOver : T ⟶ S.H)
    (m : ((schemeStack S.H.left).toSchPseudofunctor.obj ⟨op T.left⟩) ⥤ ((schemeStack
        S.H.left).toSchPseudofunctor.obj ⟨op T.left⟩)) (m' : ((schemeStack
        S.H.left).toSchPseudofunctor.obj ⟨op T'.left⟩) ⥤ ((schemeStack S.H.left).toSchPseudofunctor.obj
        ⟨op T'.left⟩)) (M : (S.Z.X.toSchPseudofunctor.obj ⟨op T.left⟩) ⥤ (S.Z.X.toSchPseudofunctor.obj ⟨op
        T.left⟩)) (M' : (S.Z.X.toSchPseudofunctor.obj ⟨op T'.left⟩) ⥤ (S.Z.X.toSchPseudofunctor.obj ⟨op
        T'.left⟩))
    (κ : (S.fibFunctor T) ⋙ M ≅ (S.scaleQ T r) ⋙ (S.fibFunctor T)) (κ' : (S.fibFunctor T') ⋙ M' ≅
        (S.scaleQ T' (f.left.appTop r)) ⋙ (S.fibFunctor T'))
    (pb : ∀ z : (S.Z.X.toSchPseudofunctor.obj ⟨op T.left⟩), M'.obj ((S.Z.X.toSchPseudofunctor.map
        f.left.op.toLoc).toFunctor.obj z) ⟶ (S.Z.X.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj
        (M.obj z))
    (hqR : ∀ y, pb ((S.fibFunctor T).obj y) ≫ (S.Z.X.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.map
        (κ.hom.app y) ≫ eqToHom (S.pull_obj_fibOver f ((S.scaleQ T r).obj y)) =
      M'.map (eqToHom (S.pull_obj_fibOver f y)) ≫ κ'.hom.app ((S.Q.map f.op.toLoc).toFunctor.obj y) ≫
        (S.fibFunctor T').map ((S.scaleQRestrictIso f r).hom.app y))
    (τ : (S.trivialQuotObj T' (f ≫ cOver)) ⟶ (S.Q.map f.op.toLoc).toFunctor.obj (S.trivialQuotObj T
        cOver)) (τ₂ : (S.trivialQuotObj T' (S.scalePt T' (f.left.appTop r) (f ≫ cOver))) ⟶ (S.Q.map
        f.op.toLoc).toFunctor.obj (S.trivialQuotObj T (S.scalePt T r cOver)))
    (hs : (S.scaleQ T' (f.left.appTop r)).map τ ≫ (S.scaleQRestrictIso f r).hom.app (S.trivialQuotObj T
        cOver) ≫ (S.Q.map f.op.toLoc).toFunctor.map (S.trivialQuotObjScaleIso T r cOver).hom =
        (S.trivialQuotObjScaleIso T' (f.left.appTop r) (f ≫ cOver)).hom ≫ τ₂)
    (θ : m ⋙ (S.atlasTrans.app ⟨op T.left⟩).toFunctor ≅ (S.atlasTrans.app ⟨op T.left⟩).toFunctor ⋙ M) (θ'
        : m' ⋙ (S.atlasTrans.app ⟨op T'.left⟩).toFunctor ≅ (S.atlasTrans.app ⟨op T'.left⟩).toFunctor ⋙ M')
    (p : m'.obj (((schemeStack S.H.left).toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj
        ⟨⟨cOver.left⟩⟩) ⟶ ((schemeStack S.H.left).toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj
        (m.obj ⟨⟨cOver.left⟩⟩))
    (ha : (S.fibFunctor T).obj (S.trivialQuotObj T cOver) = (S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj
        ⟨⟨cOver.left⟩⟩) (hw : (S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj (m.obj ⟨⟨cOver.left⟩⟩) =
        (S.fibFunctor T).obj (S.trivialQuotObj T (S.scalePt T r cOver)))
    (ha1 : (S.fibFunctor T').obj (S.trivialQuotObj T' (f ≫ cOver)) = (S.atlasTrans.app ⟨op
        T'.left⟩).toFunctor.obj (((schemeStack S.H.left).toSchPseudofunctor.map
        f.left.op.toLoc).toFunctor.obj ⟨⟨cOver.left⟩⟩)) (hw1 : (S.atlasTrans.app ⟨op
        T'.left⟩).toFunctor.obj (m'.obj (((schemeStack S.H.left).toSchPseudofunctor.map
        f.left.op.toLoc).toFunctor.obj ⟨⟨cOver.left⟩⟩)) = (S.fibFunctor T').obj (S.trivialQuotObj T'
        (S.scalePt T' (f.left.appTop r) (f ≫ cOver))))
    (e₂ : (S.fibFunctor T').obj ((S.Q.map f.op.toLoc).toFunctor.obj (S.trivialQuotObj T cOver)) =
        (S.Z.X.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj ((S.atlasTrans.app ⟨op
        T.left⟩).toFunctor.obj ⟨⟨cOver.left⟩⟩))
    (hn : eqToHom ha1 ≫ (S.atlasTrans.naturality f.left.op.toLoc).hom.toNatTrans.app ⟨⟨cOver.left⟩⟩ =
        (S.fibFunctor T').map τ ≫ eqToHom e₂)
    (e₃ : (S.fibFunctor T').obj ((S.Q.map f.op.toLoc).toFunctor.obj (S.trivialQuotObj T (S.scalePt T r
        cOver))) = (S.Z.X.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj ((S.atlasTrans.app ⟨op
        T.left⟩).toFunctor.obj (m.obj ⟨⟨cOver.left⟩⟩)))
    (hnw : (S.atlasTrans.app ⟨op T'.left⟩).toFunctor.map p ≫ (S.atlasTrans.naturality
        f.left.op.toLoc).hom.toNatTrans.app (m.obj ⟨⟨cOver.left⟩⟩) = eqToHom hw1 ≫ (S.fibFunctor T').map
        τ₂ ≫ eqToHom e₃)
    (hθ' : θ'.hom.app (((schemeStack S.H.left).toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj
        ⟨⟨cOver.left⟩⟩) =
      eqToHom hw1 ≫ (S.fibFunctor T').map (S.trivialQuotObjScaleIso T' (f.left.appTop r) (f ≫ cOver)).inv
        ≫ κ'.inv.app (S.trivialQuotObj T' (f ≫ cOver)) ≫ M'.map (eqToHom ha1))
    (hθ : θ.hom.app ⟨⟨cOver.left⟩⟩ = eqToHom hw ≫ (S.fibFunctor T).map (S.trivialQuotObjScaleIso T r
        cOver).inv ≫ κ.inv.app (S.trivialQuotObj T cOver) ≫ M.map (eqToHom ha)) :
    θ'.hom.app (((schemeStack S.H.left).toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj
        ⟨⟨cOver.left⟩⟩) ≫ M'.map ((S.atlasTrans.naturality f.left.op.toLoc).hom.toNatTrans.app
        ⟨⟨cOver.left⟩⟩) ≫ pb ((S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj ⟨⟨cOver.left⟩⟩) =
      (S.atlasTrans.app ⟨op T'.left⟩).toFunctor.map p ≫ (S.atlasTrans.naturality
        f.left.op.toLoc).hom.toNatTrans.app (m.obj ⟨⟨cOver.left⟩⟩) ≫ (S.Z.X.toSchPseudofunctor.map
        f.left.op.toLoc).toFunctor.map (θ.hom.app ⟨⟨cOver.left⟩⟩) :=
  natural_law (S.atlasTrans.app ⟨op T.left⟩).toFunctor (S.atlasTrans.app ⟨op T'.left⟩).toFunctor
        ((schemeStack S.H.left).toSchPseudofunctor.map f.left.op.toLoc).toFunctor m m' (S.fibFunctor T)
        (S.fibFunctor T') (S.Q.map f.op.toLoc).toFunctor (S.Z.X.toSchPseudofunctor.map
        f.left.op.toLoc).toFunctor M M' (S.scaleQ T r) (S.scaleQ T' (f.left.appTop r))
    (fun y => S.pull_obj_fibOver f y) (fun g => S.pull_map_fibOver f g)
    κ κ' (fun y => (S.scaleQRestrictIso f r).hom.app y) pb hqR
    (S.trivialQuotObj T cOver) (S.trivialQuotObj T (S.scalePt T r cOver)) (S.trivialQuotObjScaleIso T r
        cOver) (S.trivialQuotObj T' (f ≫ cOver)) (S.trivialQuotObj T' (S.scalePt T' (f.left.appTop r) (f ≫
        cOver))) (S.trivialQuotObjScaleIso T' (f.left.appTop r) (f ≫ cOver)) τ τ₂ hs θ θ'
        (S.atlasTrans.naturality f.left.op.toLoc).hom.toNatTrans ⟨⟨cOver.left⟩⟩ p ha hw ha1 hw1 e₂ hn e₃
        hnw hθ' hθ

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
