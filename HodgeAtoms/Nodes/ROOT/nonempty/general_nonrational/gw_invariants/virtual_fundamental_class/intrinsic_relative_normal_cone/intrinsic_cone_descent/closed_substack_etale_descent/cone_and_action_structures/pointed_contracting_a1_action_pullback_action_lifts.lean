module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.two_fibre_product_universal_comm_app

public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false

set_option hygiene false in
local notation "fst[" f ", " g "]" => TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
set_option hygiene false in
local notation "snd[" f ", " g "]" => TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
set_option hygiene false in
local notation "comm[" f ", " g "]" => TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f g

open CategoricalPullback

set_option hygiene false in
local notation "line[" S "]" => HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)
local notation "domainY[" Y ", " q ", " g ", " pY "]" =>
  actionDomain Y (twoFibreProductStack q g) snd[q, g] pY
local notation "leftY[" S ", " q ", " g ", " pY "]" => fst[snd[line[S], pY], snd[q, g]]
local notation "rightY[" S ", " q ", " g ", " pY "]" => snd[snd[line[S], pY], snd[q, g]]
local notation "atTest(" f ", " T ")" => ((f).app ⟨op T⟩).toFunctor
local notation "at2(" η ", " T ", " x ")" => ((η).as.app ⟨op T⟩).toNatTrans.app x

/-- The three lifts defining the base-changed multiplication and their projection cells. -/
structure PointedContractingA1Action.PullbackActionLifts {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) where
  onLine : domainY[Y, q, g, pY] ⟶ a1OfX X p
  onDomain : domainY[Y, q, g, pY] ⟶ actionDomain X Z q p
  action : domainY[Y, q, g, pY] ⟶ (twoFibreProductStack q g).toSchPseudofunctor
  lineFst : onLine ≫ fst[line[S], p] ≅ leftY[S, q, g, pY] ≫ fst[line[S], pY]
  lineSnd : onLine ≫ snd[line[S], p] ≅ (leftY[S, q, g, pY] ≫ snd[line[S], pY]) ≫ g
  domainFst : onDomain ≫ fst[snd[line[S], p], q] ≅ onLine
  domainSnd : onDomain ≫ snd[snd[line[S], p], q] ≅ rightY[S, q, g, pY] ≫ fst[q, g]
  actionFst : action ≫ fst[q, g] ≅ onDomain ≫ A.action
  actionSnd : action ≫ snd[q, g] ≅ rightY[S, q, g, pY] ≫ snd[q, g]
  domain_coherence : ∀ (T : Scheme.{u}) (x : (domainY[Y, q, g, pY]).obj ⟨op T⟩),
    (at2(domainFst.hom, T, x)).snd ≫ at2(lineSnd.hom, T, x) ≫
        atTest(g, T).map x.iso.hom ≫ (atTest(rightY[S, q, g, pY], T).obj x).iso.inv =
      (atTest(onDomain, T).obj x).iso.hom ≫ atTest(q, T).map (at2(domainSnd.hom, T, x))

  action_coherence : ∀ (T : Scheme.{u}) (x : (domainY[Y, q, g, pY]).obj ⟨op T⟩),
    atTest(q, T).map (at2(actionFst.hom, T, x)) ≫
        (at2(A.action_over.hom, T, atTest(onDomain, T).obj x) ≫
          atTest(q, T).map (at2(domainSnd.hom, T, x)) ≫
          (atTest(rightY[S, q, g, pY], T).obj x).iso.hom) =
      (atTest(action, T).obj x).iso.hom ≫ atTest(g, T).map (at2(actionSnd.hom, T, x))

set_option backward.isDefEq.respectTransparency false in
/-- Construct the affine-line, action-domain, and multiplication lifts by the 2-fibre product API. -/
def PointedContractingA1Action.pullbackActionLifts {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) :
    A.PullbackActionLifts g pY := by
  let line := line[S]
  let qY := snd[q, g]
  let l := fst[snd[line, pY], qY]
  let w := snd[snd[line, pY], qY]
  let y := l ≫ snd[line, pY]
  let z := w ≫ fst[q, g]
  let iY : y ≅ w ≫ qY := comm[snd[line, pY], qY]
  let toLine := l ≫ fst[line, pY]
  let baseIso : toLine ≫ line ≅ (y ≫ g) ≫ p :=
    α_ l (fst[line, pY]) line ≪≫ whiskerLeftIso l comm[line, pY] ≪≫
      (α_ l (snd[line, pY]) pY).symm ≪≫ whiskerLeftIso y gOver.symm ≪≫
      (α_ y g p).symm
  let onLine := twoFibreProductLift.{u, u + 1} line p toLine (y ≫ g) baseIso
  let lineSnd := twoFibreProductLift_sndIso.{u, u + 1} line p toLine (y ≫ g) baseIso
  let toZ : onLine ≫ snd[line, p] ≅ z ≫ q :=
    lineSnd ≪≫ whiskerRightIso iY g ≪≫ α_ w qY g ≪≫
      whiskerLeftIso w comm[q, g].symm ≪≫ (α_ w (fst[q, g]) q).symm
  let onDomain := twoFibreProductLift.{u, u + 1} (snd[line, p]) q onLine z toZ
  let domainFst := twoFibreProductLift_fstIso.{u, u + 1} (snd[line, p]) q onLine z toZ
  let domainSnd := twoFibreProductLift_sndIso.{u, u + 1} (snd[line, p]) q onLine z toZ
  let γ := onDomain ≫ A.action
  let γOver : γ ≫ q ≅ (w ≫ qY) ≫ g :=
    α_ onDomain A.action q ≪≫ whiskerLeftIso onDomain A.action_over ≪≫
      (α_ onDomain (snd[snd[line, p], q]) q).symm ≪≫
      whiskerRightIso domainSnd q ≪≫ α_ w (fst[q, g]) q ≪≫
      whiskerLeftIso w comm[q, g] ≪≫ (α_ w qY g).symm
  let action := twoFibreProductLift.{u, u + 1} q g γ (w ≫ qY) γOver
  let actionFst := twoFibreProductLift_fstIso.{u, u + 1} q g γ (w ≫ qY) γOver
  let actionSnd := twoFibreProductLift_sndIso.{u, u + 1} q g γ (w ≫ qY) γOver
  refine {
    onLine := onLine
    onDomain := onDomain
    action := action
    lineFst := twoFibreProductLift_fstIso.{u, u + 1} line p toLine (y ≫ g) baseIso
    lineSnd := lineSnd
    domainFst := domainFst
    domainSnd := domainSnd
    actionFst := actionFst
    actionSnd := actionSnd
    domain_coherence := ?_
    action_coherence := ?_ }
  · intro T x
    have hToZ : at2(toZ.hom, T, x) = at2(lineSnd.hom, T, x) ≫
        atTest(g, T).map x.iso.hom ≫ (atTest(w, T).obj x).iso.inv := by
      simp [toZ, iY]
    have h := twoFibreProduct_universal_comm_app.{u, u + 1} (snd[line, p]) q _ toZ
      onDomain domainFst domainSnd
      (twoFibreProductLift_comm.{u, u + 1} (snd[line, p]) q onLine z toZ) ⟨op T⟩ x
    rw [hToZ] at h
    exact h
  · intro T x
    have hAction : at2(γOver.hom, T, x) =
        at2(A.action_over.hom, T, atTest(onDomain, T).obj x) ≫
          atTest(q, T).map (at2(domainSnd.hom, T, x)) ≫ (atTest(w, T).obj x).iso.hom := by
      simp [γOver]
      erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.comp_id]
    have h := twoFibreProduct_universal_comm_app.{u, u + 1} q g _ γOver
      action actionFst actionSnd
      (twoFibreProductLift_comm.{u, u + 1} q g γ (w ≫ qY) γOver) ⟨op T⟩ x
    rw [hAction] at h
    exact h

end HodgeAtoms.Cones
