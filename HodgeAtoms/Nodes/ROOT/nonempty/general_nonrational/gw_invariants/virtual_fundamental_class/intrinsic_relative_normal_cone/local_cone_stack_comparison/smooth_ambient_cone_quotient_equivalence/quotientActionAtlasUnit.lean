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

lemma atlas_unit (T : Over X) (cOver : T ⟶ S.H) :
    (S.atlasTrans.app ⟨op T.left⟩).toFunctor.map
          ((S.coneScaling.1.unitIso T.left).hom.app ⟨⟨cOver.left⟩⟩) ≫
        (S.atlasActMod T.left 1).hom.app ⟨⟨cOver.left⟩⟩ =
      (S.quotientAction.unitIso T.left).hom.app
        ((S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj ⟨⟨cOver.left⟩⟩) := by
  have h : (S.atlasActMod T.left 1).hom.app ⟨⟨cOver.left⟩⟩ =
      (S.actIsoOf T 1 cOver (S.quotientAction.m T.left 1) (S.compareM T 1)
        (S.atlasTrans_scaledObj T 1 cOver) (S.atlasTrans_objOver T cOver).symm).hom :=
    (S.atlasActMod_app T 1 cOver _ rfl (S.atlasTrans_scaledObj T 1 cOver)
      (S.atlasTrans_objOver T cOver).symm).trans (S.actIsoOf_hom T 1 cOver _ _ _ _).symm
  have hz := atom_obj_eq ((S.coneScaling.1.unitIso T.left).hom.app ⟨⟨cOver.left⟩⟩)
  exact unit_law (S.atlasTrans.app ⟨op T.left⟩).toFunctor (S.coneScaling.1.m T.left 1)
    (S.quotientAction.m T.left 1) (S.coneScaling.1.unitIso T.left).hom
    (S.quotientAction.unitIso T.left).hom (S.atlasActMod T.left 1) ⟨⟨cOver.left⟩⟩ _ h
    (congrArg (S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj hz) (map_point_hom _ _)
    (S.unitB T cOver _)

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
