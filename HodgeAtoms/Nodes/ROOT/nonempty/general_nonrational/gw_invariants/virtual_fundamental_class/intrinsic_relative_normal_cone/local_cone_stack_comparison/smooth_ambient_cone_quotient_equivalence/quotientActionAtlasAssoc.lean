module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlas.component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasAssocBridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasAssocActions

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

lemma atlas_assoc
    (hMul : ∀ (T : Over X) (r t : Γ(T.left, ⊤)) (x : S.Q.obj ⟨op T⟩),
    (S.quotientAction.assocIso T.left r t).hom.app ((S.fibFunctor T).obj x) ≫
        (S.quotientAction.m T.left r).map ((S.compareM T t).hom.app x) ≫
        (S.compareM T r).hom.app ((S.scaleQ T t).obj x) =
      (S.compareM T (r * t)).hom.app x ≫
        (S.fibFunctor T).map ((S.scaleQMulIso T r t).hom.app x))
    (T : Over X) (r t : Γ(T.left, ⊤)) (cOver : T ⟶ S.H) :
    (S.atlasActMod T.left (r * t)).hom.app ⟨⟨cOver.left⟩⟩ ≫
        (S.quotientAction.assocIso T.left r t).hom.app
          ((S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj ⟨⟨cOver.left⟩⟩) =
      (S.atlasTrans.app ⟨op T.left⟩).toFunctor.map
          ((S.coneScaling.1.assocIso T.left r t).hom.app ⟨⟨cOver.left⟩⟩) ≫
        (S.atlasActMod T.left r).hom.app ((S.coneScaling.1.m T.left t).obj ⟨⟨cOver.left⟩⟩) ≫
        (S.quotientAction.m T.left r).map ((S.atlasActMod T.left t).hom.app ⟨⟨cOver.left⟩⟩) := by
  refine atlas_assoc_bridge S.H.left S.H.hom S.Z.X S.Z.toBase S.Q S.fibFunctor S.scaleQ S.atlasTrans
    S.coneScaling.1 S.quotientAction S.compareM S.atlasActMod S.scaleQMulIso hMul T r t ⟨⟨cOver.left⟩⟩ ?_
  exact S.atlas_assoc_actions S.coneScaling.1.m S.quotientAction.m S.compareM S.atlasActMod
    S.scaledPoint S.atlasTrans_scaledObj S.atlasActMod_app T r t cOver

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
