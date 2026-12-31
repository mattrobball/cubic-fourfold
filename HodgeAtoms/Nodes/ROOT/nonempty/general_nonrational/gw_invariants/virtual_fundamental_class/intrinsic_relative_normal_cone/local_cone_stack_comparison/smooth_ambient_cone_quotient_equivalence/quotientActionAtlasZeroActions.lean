module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlas.component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasGeneric

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasZeroApp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasZeroCore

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

lemma atlas_zero_actions
    (A : PointedContractingA1Action (schemeStack X) (schemeStack S.H.left)
      (schemeStackMap S.H.hom) (schemeStackMap (𝟙 X)))
    (B : PointedContractingA1Action (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X)))
    (κ : ∀ (T : Over X) (r : Γ(T.left, ⊤)),
      S.fibFunctor T ⋙ B.m T.left r ≅ S.scaleQ T r ⋙ S.fibFunctor T)
    (θ : ∀ (T : Scheme.{0}) (r : Γ(T, ⊤)),
      A.m T r ⋙ (S.atlasTrans.app ⟨op T⟩).toFunctor ≅
        (S.atlasTrans.app ⟨op T⟩).toFunctor ⋙ B.m T r)
    (atlasTrans_scaledObj : ∀ (T : Over X) (r : Γ(T.left, ⊤)) (d : T ⟶ S.H),
    (S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj ((A.m T.left r).obj ⟨⟨d.left⟩⟩) =
      (S.fibFunctor T).obj (S.trivialQuotObj T (S.scalePt T r d)))
    (atlasActMod_app : ∀ (T : Over X) (r : Γ(T.left, ⊤)) (d : T ⟶ S.H)
    (c : (schemeStack S.H.left).toSchPseudofunctor.obj ⟨op T.left⟩) (hc : c = ⟨⟨d.left⟩⟩)
    (h₁ : (S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj ((A.m T.left r).obj c) =
      (S.fibFunctor T).obj (S.trivialQuotObj T (S.scalePt T r d)))
    (h₂ : (S.fibFunctor T).obj (S.trivialQuotObj T d) =
      (S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj c),
    (θ T.left r).hom.app c =
      eqToHom h₁ ≫ (S.fibFunctor T).map (S.trivialQuotObjScaleIso T r d).inv ≫
        (κ T r).inv.app (S.trivialQuotObj T d) ≫
        (B.m T.left r).map (eqToHom h₂))
    (W : A.zeroSection ≫ S.atlasTrans ≅ B.zeroSection)
    (hW : ∀ (T : Scheme.{0}) (a : T ⟶ X), ∃ h, (W.hom.as.app ⟨op T⟩).toNatTrans.app
      (show (schemeStack X).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨a⟩⟩) = eqToHom h)
    (hζ : ∀ (T : Over X) (x : S.Q.obj ⟨op T⟩), ∃ h,
      (B.zeroIso T.left).hom.app ((S.fibFunctor T).obj x) =
        (κ T 0).hom.app x ≫ (S.fibFunctor T).map ((S.scaleQZeroIso T).hom.app x) ≫ eqToHom h)
    (T : Over X) (cOver : T ⟶ S.H) :
    (S.atlasTrans.app ⟨op T.left⟩).toFunctor.map
          ((A.zeroIso T.left).hom.app ⟨⟨cOver.left⟩⟩) ≫
        (W.hom.as.app ⟨op T.left⟩).toNatTrans.app
          (((schemeStackMap S.H.hom).app ⟨op T.left⟩).toFunctor.obj ⟨⟨cOver.left⟩⟩) =
      (θ T.left 0).hom.app ⟨⟨cOver.left⟩⟩ ≫
        (B.zeroIso T.left).hom.app
          ((S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj ⟨⟨cOver.left⟩⟩) ≫
        (B.zeroSection.app ⟨op T.left⟩).toFunctor.map
          ((S.atlasOverX.hom.as.app ⟨op T.left⟩).toNatTrans.app ⟨⟨cOver.left⟩⟩) := by
  obtain ⟨_, hzero⟩ := hζ T (S.trivialQuotObj T cOver)
  have ha := (S.atlasTrans_objOver T cOver).symm
  have hw := atlasTrans_scaledObj T 0 cOver
  exact S.atlas_zero_core T cOver (A.m T.left 0)
    (B.m T.left 0) (A.zeroSection.app ⟨op T.left⟩).toFunctor
    (B.zeroSection.app ⟨op T.left⟩).toFunctor
    (κ T 0) (B.zeroIso T.left).hom
    (fun _ => hzero)
    (θ T.left 0) (A.zeroIso T.left).hom
    (W.hom.as.app ⟨op T.left⟩).toNatTrans
    (hW T.left) ha hw (atlasActMod_app T 0 cOver _ rfl hw ha)

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
