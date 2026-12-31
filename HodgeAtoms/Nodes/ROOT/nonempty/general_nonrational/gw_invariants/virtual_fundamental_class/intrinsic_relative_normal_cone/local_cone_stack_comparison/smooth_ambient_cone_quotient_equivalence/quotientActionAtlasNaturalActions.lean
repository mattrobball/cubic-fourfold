module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlas.component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasGeneric
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasNaturalCore

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasNaturalPoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.fibOverMap

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasNaturalBridge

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

lemma atlas_natural_actions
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

    {T T' : Over X} (f : T' ⟶ T) (r : Γ(T.left, ⊤)) (cOver : T ⟶ S.H)
    (α : ∀ y₀ : S.Z.X.toSchPseudofunctor.obj ⟨op T.left⟩,
        (M T'.left (f.left.appTop r)).obj ((S.Z.X.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj y₀) ⟶
          (S.Z.X.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj ((M T.left r).obj y₀))
      (β : (m T'.left (f.left.appTop r)).obj
        (((schemeStack S.H.left).toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj ⟨⟨cOver.left⟩⟩) ⟶
        ((schemeStack S.H.left).toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj ((m T.left r).obj ⟨⟨cOver.left⟩⟩))
    (hm : ∀ (x : S.Q.obj ⟨op T⟩), α ((S.fibFunctor T).obj x) ≫ (S.Z.X.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.map
        ((κ T r).hom.app x) ≫ eqToHom (S.pull_obj_fibOver f ((S.scaleQ T r).obj x)) = (M T'.left (f.left.appTop r)).map
        (eqToHom (S.pull_obj_fibOver f x)) ≫ (κ T' (f.left.appTop r)).hom.app ((S.Q.map f.op.toLoc).toFunctor.obj x) ≫ (S.fibFunctor
        T').map ((S.scaleQRestrictIso f r).hom.app x)) :
      (θ T'.left (f.left.appTop r)).hom.app (((schemeStack S.H.left).toSchPseudofunctor.map
        f.left.op.toLoc).toFunctor.obj ⟨⟨cOver.left⟩⟩) ≫ (M T'.left (f.left.appTop r)).map ((S.atlasTrans.naturality
        f.left.op.toLoc).hom.toNatTrans.app ⟨⟨cOver.left⟩⟩) ≫ α ((S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj ⟨⟨cOver.left⟩⟩) = (S.atlasTrans.app ⟨op
        T'.left⟩).toFunctor.map (β) ≫ (S.atlasTrans.naturality f.left.op.toLoc).hom.toNatTrans.app ((m T.left
        r).obj ⟨⟨cOver.left⟩⟩) ≫ ((S.Z.X.toSchPseudofunctor.map f.left.op.toLoc).toFunctor).map ((θ T.left r).hom.app ⟨⟨cOver.left⟩⟩) := by
  let s := S.scalePt T r cOver
  have hrest := S.trivialQuotObjScaleIso_restrict f r cOver
  have hline : f ≫ s = S.scalePt T' (f.left.appTop r) (f ≫ cOver) := by
    dsimp only [s, scalePt]
    rw [Limits.prod.comp_lift_assoc]
    congr 2
    ext1
    change f.left ≫ AffineSpace.homOfVector T.hom _ = AffineSpace.homOfVector T'.hom _
    have hw : f.left ≫ T.hom = T'.hom := Over.w f
    rw [AffineSpace.comp_homOfVector, hw]
    rfl
  let x := S.trivialQuotObj T cOver
  let y := S.trivialQuotObj T s
  let x' := S.trivialQuotObj T' (f ≫ cOver)
  let y' := S.trivialQuotObj T' (S.scalePt T' (f.left.appTop r) (f ≫ cOver))
  let τ : x' ⟶ (S.Q.map f.op.toLoc).toFunctor.obj x := (S.trivialQuotObjPullIso f cOver).inv
  let τ₂ : y' ⟶ (S.Q.map f.op.toLoc).toFunctor.obj y :=
    eqToHom (congrArg (S.trivialQuotObj T') hline.symm) ≫ (S.trivialQuotObjPullIso f s).inv
  have hs : (S.scaleQ T' (f.left.appTop r)).map τ ≫ (S.scaleQRestrictIso f r).hom.app x ≫
        (S.Q.map f.op.toLoc).toFunctor.map (S.trivialQuotObjScaleIso T r cOver).hom =
      (S.trivialQuotObjScaleIso T' (f.left.appTop r) (f ≫ cOver)).hom ≫ τ₂ :=
    move_inv _ _ _ (S.trivialQuotObjPullIso f s) _ _ hrest
  have ha : (S.fibFunctor T).obj x =
      (S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj ⟨⟨cOver.left⟩⟩ :=
    (S.atlasTrans_objOver T cOver).symm
  have hw := atlasTrans_scaledObj T r cOver
  have ha1 : (S.fibFunctor T').obj x' = (S.atlasTrans.app ⟨op T'.left⟩).toFunctor.obj
      (((schemeStack S.H.left).toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj
        ⟨⟨cOver.left⟩⟩) :=
    S.atlasTrans_objOver' T' (f ≫ cOver) (f.left ≫ cOver.left) rfl
  have hw1 := atlasTrans_scaledObj T' (f.left.appTop r) (f ≫ cOver)
  have e₂ : (S.fibFunctor T').obj ((S.Q.map f.op.toLoc).toFunctor.obj x) =
      (S.Z.X.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj
        ((S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj ⟨⟨cOver.left⟩⟩) :=
    (S.pull_obj_fibOver f x).symm.trans
      (congrArg (S.Z.X.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj ha)
  have hn := S.atlasTrans_naturalityOver f cOver cOver.left rfl ha1 e₂
  have hz := scaledPoint T r cOver
  have e₃ : (S.fibFunctor T').obj ((S.Q.map f.op.toLoc).toFunctor.obj y) =
      (S.Z.X.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj
        ((S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj
          ((m T.left r).obj ⟨⟨cOver.left⟩⟩)) :=
    (S.pull_obj_fibOver f y).symm.trans
      (congrArg (S.Z.X.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj hw.symm)
  have hnw := S.atlas_natural_point f s y' (congrArg (S.trivialQuotObj T') hline.symm) _ hz
    β hw1 e₃
  exact S.atlas_natural_core f r cOver
    (m T.left r) (m T'.left (f.left.appTop r))
    (M T.left r) (M T'.left (f.left.appTop r))
    (κ T r) (κ T' (f.left.appTop r))
    α
    hm τ τ₂ hs
    (θ T.left r) (θ T'.left (f.left.appTop r))
    β
    ha hw ha1 hw1 e₂ hn e₃ hnw
    (atlasActMod_app T' (f.left.appTop r) (f ≫ cOver) _ rfl hw1 ha1)
    (atlasActMod_app T r cOver _ rfl hw ha)

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
