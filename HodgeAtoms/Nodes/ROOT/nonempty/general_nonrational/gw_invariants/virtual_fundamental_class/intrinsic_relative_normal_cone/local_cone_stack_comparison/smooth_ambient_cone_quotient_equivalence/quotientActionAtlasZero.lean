module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlas.component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasGeneric

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasZeroApp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasZeroCore

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasZeroActions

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

lemma atlas_zero (T : Over X) (cOver : T ⟶ S.H) :
    (S.atlasTrans.app ⟨op T.left⟩).toFunctor.map
          ((S.coneScaling.1.zeroIso T.left).hom.app ⟨⟨cOver.left⟩⟩) ≫
        (S.atlasZeroFull.1.hom.as.app ⟨op T.left⟩).toNatTrans.app
          (((schemeStackMap S.H.hom).app ⟨op T.left⟩).toFunctor.obj ⟨⟨cOver.left⟩⟩) =
      (S.atlasActMod T.left 0).hom.app ⟨⟨cOver.left⟩⟩ ≫
        (S.quotientAction.zeroIso T.left).hom.app
          ((S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj ⟨⟨cOver.left⟩⟩) ≫
        (S.quotientAction.zeroSection.app ⟨op T.left⟩).toFunctor.map
          ((S.atlasOverX.hom.as.app ⟨op T.left⟩).toNatTrans.app ⟨⟨cOver.left⟩⟩) :=
  S.atlas_zero_actions S.coneScaling.1 S.quotientAction S.compareM S.atlasActMod
    S.atlasTrans_scaledObj S.atlasActMod_app S.atlasZeroFull.1 S.atlasZeroFull.2
    (fun T x => ⟨_, S.compareM_zero T x⟩) T cOver

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
