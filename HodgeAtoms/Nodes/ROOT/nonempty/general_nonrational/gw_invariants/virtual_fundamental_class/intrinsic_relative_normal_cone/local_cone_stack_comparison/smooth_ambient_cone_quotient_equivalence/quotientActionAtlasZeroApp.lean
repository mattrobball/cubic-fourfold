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

lemma atlasZeroFull_app (T : Scheme.{0}) (a : T ⟶ X) :
    ∃ h, ((eqToIso (congrArg (· ≫ S.atlasTrans) S.coneScaling.2.1) ≪≫ S.atlasZeroMod ≪≫
          eqToIso S.quotientAction_zeroSection.symm).hom.as.app ⟨op T⟩).toNatTrans.app
      (show (schemeStack X).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨a⟩⟩) = eqToHom h := by
  have h0 := S.atlasZeroMod_hom_app T a
  refine ⟨by rw [S.coneScaling.2.1, S.quotientAction_zeroSection]; exact S.atlasZero_obj a,
    (eqToIso_trans_app (congrArg (· ≫ S.atlasTrans) S.coneScaling.2.1) S.atlasZeroMod
      S.quotientAction_zeroSection.symm ⟨op T⟩
      (show (schemeStack X).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨a⟩⟩)).trans ?_⟩
  exact (congrArg (fun k => eqToHom _ ≫ k ≫ eqToHom _) h0).trans
    ((congrArg (eqToHom _ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _))

/-- The comparison between the zero sections of the two actions along the atlas. -/
def atlasZeroFull : { W : S.coneScaling.1.zeroSection ≫ S.atlasTrans ≅ S.quotientAction.zeroSection //
    ∀ (T : Scheme.{0}) (a : T ⟶ X), ∃ h, (W.hom.as.app ⟨op T⟩).toNatTrans.app
      (show (schemeStack X).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨a⟩⟩) = eqToHom h } := by
  exact ⟨eqToIso (congrArg (· ≫ S.atlasTrans) S.coneScaling.2.1) ≪≫ S.atlasZeroMod ≪≫
    eqToIso S.quotientAction_zeroSection.symm, S.atlasZeroFull_app⟩

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
