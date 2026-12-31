module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.target_map_iso
public import HodgeAtoms.Nodes.Concepts.scheme_stack_map_to_scheme_pullback_projections
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Limits Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

set_option backward.isDefEq.respectTransparency false in
/-- On a moduli chart lying over a target trivializing chart, evaluation
on the pulled back universal curve factors through the scheme pullback. -/
theorem verticalEvaluationChartLift
    {U M : StackInGroupoids.{u}} {Y B V T : Scheme.{u}}
    (π : St[U] ⟶ St[M]) (F : St[U] ⟶ St[(schemeStack Y)])
    (v : St[M] ⟶ St[(schemeStack B)]) (p : Y ⟶ B) (a : V ⟶ B)
    (t : St[(schemeStack T)] ⟶ St[M])
    (b : St[(schemeStack T)] ⟶ St[(schemeStack V)])
    (e : F ≫ schemeStackMap p ≅ π ≫ v)
    (d : t ≫ v ≅ b ≫ schemeStackMap a) :
    let r := TauCeti.Stack.twoFiberProduct.fst.{u+1,u} π t
    ∃ l : St[(twoFibreProductStack π t)] ⟶ St[(schemeStack (pullback p a))],
      Nonempty (r ≫ F ≅ l ≫ schemeStackMap (pullback.fst p a)) := by
  intro r
  let s := TauCeti.Stack.twoFiberProduct.snd.{u+1,u} π t
  let x : St[(twoFibreProductStack π t)] ⟶ St[(schemeStack Y)] := r ≫ F
  let y : St[(twoFibreProductStack π t)] ⟶ St[(schemeStack V)] := s ≫ b
  have w : x ≫ schemeStackMap p = y ≫ schemeStackMap a :=
    hom_schemeStack_eq_of_iso ((α_ r F (schemeStackMap p)) ≪≫ Bicategory.whiskerLeftIso r e ≪≫
      (α_ r π v).symm ≪≫ Bicategory.whiskerRightIso (twoFibreProductComm π t) v ≪≫
      (α_ s t v) ≪≫ Bicategory.whiskerLeftIso s d ≪≫ (α_ s b (schemeStackMap a)).symm)
  refine ⟨schemeStackMapToSchemePullback p a x y w, ⟨strongTransIsoSchemeStackOfObjEq ?_⟩⟩
  intro W z
  exact (schemeStackMapToSchemePullbackProjections p a x y w ⟨op W⟩ z).1.symm

end HodgeAtoms.Stack
