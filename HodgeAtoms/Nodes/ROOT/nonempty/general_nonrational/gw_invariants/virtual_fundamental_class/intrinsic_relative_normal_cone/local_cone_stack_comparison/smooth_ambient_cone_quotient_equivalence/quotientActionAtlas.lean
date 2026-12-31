module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasUnit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasAssoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasNatural

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasZeroApp

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasNaturalActions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlas.component.api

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

variable
    (hMul : ∀ (T : Over X) (r t : Γ(T.left, ⊤)) (x : S.Q.obj ⟨op T⟩),
    (S.quotientAction.assocIso T.left r t).hom.app ((S.fibFunctor T).obj x) ≫
        (S.quotientAction.m T.left r).map ((S.compareM T t).hom.app x) ≫
        (S.compareM T r).hom.app ((S.scaleQ T t).obj x) =
      (S.compareM T (r * t)).hom.app x ≫
        (S.fibFunctor T).map ((S.scaleQMulIso T r t).hom.app x))
    (hPull : ∀ {T T' : Over X} (f : T' ⟶ T) (r : Γ(T.left, ⊤))
    (x : S.Q.obj ⟨op T⟩),
    Cones.scalarActionPullbackAt S.Z.toBase (schemeStackMap (𝟙 X)) S.quotientAction.action
        f.left r (S.quotientAction.restrictSection f.left r) ((S.fibFunctor T).obj x) ≫
      (S.Z.X.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.map
        ((S.compareM T r).hom.app x) ≫
      eqToHom (S.pull_obj_fibOver f ((S.scaleQ T r).obj x)) =
    (S.quotientAction.m T'.left (f.left.appTop r)).map (eqToHom (S.pull_obj_fibOver f x)) ≫
      (S.compareM T' (f.left.appTop r)).hom.app ((S.Q.map f.op.toLoc).toFunctor.obj x) ≫
      (S.fibFunctor T').map ((S.scaleQRestrictIso f r).hom.app x))

include hMul hPull in
/-- The comparison identities lift the atlas to an equivariant map. -/
lemma equivariantAtlasExists :
    ∃ E : EquivariantMorphism S.coneScaling.1 S.quotientAction, E.φ = S.atlasTrans := by
  let E := (atlasEquivariantOfLaws S.H S.Z.X S.Z.toBase S.Q S.fibFunctor S.scaleQ S.atlasTrans
    S.coneScaling.1 S.quotientAction S.compareM S.atlasActMod (@scaleQRestrictIso X S) (@pull_obj_fibOver X S)
    @hPull (@atlas_natural_actions X S S.coneScaling.1.m S.quotientAction.m S.compareM S.atlasActMod
      S.scaledPoint S.atlasTrans_scaledObj S.atlasActMod_app)
    S.atlasOverX S.atlasZeroFull.1 S.atlas_unit S.atlas_zero (S.atlas_assoc hMul))
  exact ⟨E.1, E.2⟩

/-- The equivariant atlas morphism for the two scaling actions. -/
def equivariantAtlasOf : EquivariantMorphism S.coneScaling.1 S.quotientAction :=
  Classical.choose (S.equivariantAtlasExists hMul hPull)

lemma equivariantAtlasOf_φ :
    (S.equivariantAtlasOf hMul hPull).φ = S.atlasTrans :=
  Classical.choose_spec (S.equivariantAtlasExists hMul hPull)

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
