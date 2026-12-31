module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_action_lifts
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api

@[expose] public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false

set_option hygiene false in
local notation "snd[" f ", " g "]" => TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g

set_option maxHeartbeats 1700000 in
set_option backward.isDefEq.respectTransparency false in
/-- The zero section and action map after base change, with their comparisons to the
projection to the new base. -/
@[blueprint "pointed_contracting_a1_action_pullback_maps"]
def PointedContractingA1Action.pullbackMaps {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) :
    let W := twoFibreProductStack q g
    let qY := snd[q, g]
    let D := actionDomain Y W qY pY
    let line := HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)
    let proj := snd[snd[line, pY], qY]
    (Σ e : Y.toSchPseudofunctor ⟶ W.toSchPseudofunctor, e ≫ qY ≅ 𝟙 _) ×
      (Σ m : D ⟶ W.toSchPseudofunctor, m ≫ qY ≅ proj ≫ qY) := by
  let action := A.pullbackActionLifts g pY gOver
  let θ := α_ g A.zeroSection q ≪≫ whiskerLeftIso g A.zeroSection_over ≪≫ ρ_ g ≪≫ (λ_ g).symm
  exact (⟨twoFibreProductLift.{u, u + 1} q g (g ≫ A.zeroSection) (𝟙 _) θ,
      twoFibreProductLift_sndIso.{u, u + 1} q g (g ≫ A.zeroSection) (𝟙 _) θ⟩,
    ⟨action.action, action.actionSnd⟩)

end HodgeAtoms.Cones
