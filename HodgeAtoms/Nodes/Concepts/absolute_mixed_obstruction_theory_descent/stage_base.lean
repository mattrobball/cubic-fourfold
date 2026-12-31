module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.Concepts.good_pair_torsor_cotangent_base_change
public import HodgeAtoms.Nodes.«def».stack_layer.edidin_graham_relative_mixed_spaces.induced_diagram
public import HodgeAtoms.Nodes.«def».stack_layer.absolute_edidin_graham_mixed_spaces
import HodgeAtoms.Nodes.«def».stack_layer.absolute_edidin_graham_mixed_spaces.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_stage_base_smooth
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.base_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- The principal cover is the flat base change of the actual induced stage
map, with the base leg lying over the projection of the good-pair torsor. -/
theorem absoluteMixedBaseLift {k : Type u} [Field k] {r : ℕ} {v d : ℤ}
    {Q : StackOver (Spec (CommRingCat.of k))}
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of k))))))
    (a : EdidinGrahamStablePair (K := k) r v d) :
    let D := absoluteEdidinGrahamMixedSpaces q
    let f := ((D.inducedDiagram v d).stage a).left
    let W := (a.mixed D.baseAction).X
    let U := a.pair.torsorObject
    let P := (a.principalCover q).X
    let z := (StackOver.twoFibreProductSnd q a.classifying).left
    let π := schemeStackMap U.π.left
    let u : StackInGroupoids.Hom P (schemeStack U.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} z π
    let cover := (a.principalProjection q).left
    ∃ (b : StackInGroupoids.Hom (schemeStack U.E.left) W)
      (_ : Nonempty ((b ≫ (StackOver.twoFibreProductSnd D.baseAction a.classifying).left :
        (schemeStack U.E.left).toSchPseudofunctor ⟶ (schemeStack a.pair.quotient.left).toSchPseudofunctor) ≅ π))
      (cell : (cover ≫ f : P.toSchPseudofunctor ⟶ W.toSchPseudofunctor) ≅ u ≫ b),
      IsRepresentableWith (HoldsViaSome @Flat) b ∧ IsTwoCartesianWithCell f b cover u cell := by
  intro D f W U P z π u cover
  let BT := quotientStackOver (Grp.X (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))))
    (Over.mk (𝟙 (Spec (CommRingCat.of k))))
  have aux : ∀ (B : StackOver (Spec (CommRingCat.of k))) (s : StackOver.Hom B BT),
      B = BT → HEq s (𝟙 (StackOver.toOver BT)) →
      (StackOver.twoFibreProductSnd s a.classifying).left.IsFiberwiseEquiv := by
    intro B s h hs
    subst B
    cases eq_of_heq hs
    exact StackInGroupoids.twoFiberProduct.isFiberwiseEquiv_snd_id (Z := BT.X) (g := a.classifying.left)
  have he := aux D.base D.baseAction (absoluteEdidinGrahamMixedSpaces_base (q := q))
    (absoluteEdidinGrahamMixedSpaces_baseAction_heq (q := q))
  have hπ : Flat U.π.left := U.isTorsor.isFlat
  exact exists_stageBaseLift cover u z π f
    (StackOver.twoFibreProductSnd D.baseAction a.classifying).left he
    ((D.inducedDiagram v d).stageTorsor a) (twoFibreProductComm.{u, u + 1} z π)
    (IsTwoCartesianWithCell.of_square (stackTwoFibreProductCartesianSquare z π) rfl
      HEq.rfl HEq.rfl HEq.rfl)
    (schemeStackMap_representableFlat U.π.left)

end HodgeAtoms.Stack
