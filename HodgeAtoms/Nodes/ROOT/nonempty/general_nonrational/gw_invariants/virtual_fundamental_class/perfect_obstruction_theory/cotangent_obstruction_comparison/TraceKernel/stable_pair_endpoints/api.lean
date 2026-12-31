module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_pair_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.lift_pair_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_pair_endpoints
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
local notation "Modules" X:max => DifferentialStackModules X

set_option quotPrecheck false in
local notation "restrict" X:max i:max =>
  ((StackInGroupoids.toSchPseudofunctor X).map (Quiver.Hom.op i).toLoc).toFunctor
set_option quotPrecheck false in
local notation "component" p:max T:max => (Pseudofunctor.StrongTrans.app p (.mk (op T))).toFunctor
set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor
set_option quotPrecheck false in
local notation "TestPoint" g:max T:max =>
  (component g T).obj (ULift.up (Discrete.mk (𝟙 T)))
set_option quotPrecheck false in
local notation "LiftOf" i:max p:max g:max h:max γ:max T:max T':max =>
  squareZeroLiftCategory i p (TestPoint g T) (TestPoint h T')
    (squareZeroFibreComparison i p g h γ)
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] squareZeroFibreComparison squareZeroLiftingCellPullback

set_option quotPrecheck false
set_option hygiene false in
local notation "Fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{u+1,u} p q
set_option hygiene false in
local notation "Snd(" p "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{u+1,u} p q

/-- The evaluation formula of a stable map witness identifies both maps
from the thickened chart induced by the square of the restricted lifts. -/
theorem traceKernel_stable_pair_endpoints
    {S Y : Scheme.{u}} (y : Y ⟶ S) [Smooth y] {moduli : StackOver S}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack S))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford (twoFibreProductStack p q))
    (TY : Modules (schemeStack Y))
    (t : SquareZeroLiftingTest p b)
    (model : StableMapCurveModel y p q F t.T t.g)
    (w : StableMapLiftWitness y p q b F hM hU TY t model)
    (hev : stableMapEvaluateFormula y p q b F hM hU TY t model w)
    {U V : Scheme.{u}} {j : U ⟶ V} (a : U ⟶ t.T.left)
    (R : StackInGroupoids.Hom (schemeStack V) (ofAlgSpace w.X')) :
    let r := R ≫ w.r'
    let z := TestPoint r V
    let d : V ⟶ t.T' := z.snd.down.as
    ∀ (ha : a ≫ t.i = j ≫ d) (eb : r ≫ Snd(q,t.h') ≅ schemeStackMap d),
    let gu : Rep U ⟶ moduli.X.toSchPseudofunctor := schemeStackMap a ≫ t.g.left
    let hu : Rep V ⟶ B.toSchPseudofunctor := schemeStackMap d ≫ t.h'
    let γu := squareZeroLiftingCellPullback (X := moduli.X) (S := B) ha p t.g.left t.h' t.γ
    let D := squareZeroLiftCategory j p (TestPoint gu U) (TestPoint hu V)
      (squareZeroFibreComparison (X := moduli.X) (S := B) (T := U) (T' := V) j p gu hu γu)
    let c := r ≫ Fst(q,t.h')
    let δ : c ≫ q ≅ hu := (α_ r _ _) ≪≫
      Bicategory.whiskerLeftIso r (twoFibreProductComm q t.h') ≪≫
      (α_ r _ _).symm ≪≫ Bicategory.whiskerRightIso eb t.h'
    let l := Fst(p,hu)
    let s := Snd(p,hu)
    let θ : l ≫ p ≅ (s ≫ c) ≫ q :=
      twoFibreProductComm p hu ≪≫ Bicategory.whiskerLeftIso s δ.symm ≪≫ (α_ s c q).symm
    let m := twoFibreProductLift.{u,u+1,u,u+1} p q l (s ≫ c) θ
    let A := LiftOf t.i p t.g.left t.h' t.γ t.T.left t.T'
    let ρ := squareZeroLiftClassesPullback (X := moduli.X) (S := B) ha p t.g.left t.h' t.γ
    ∀ x y : isomorphismClasses.obj A,
      ∃ x' y' : D.α,
        ρ x = Quotient.mk (isIsomorphicSetoid D.α) x' ∧
        ρ y = Quotient.mk (isIsomorphicSetoid D.α) y' ∧
        let k := (squareZeroBaseChangedLiftPairSquare_exists (X := moduli.X) (S := B) j p gu hu γu y' x').choose
        (k ≫ Fst(s,s)) ≫ (m ≫ F) = R ≫ algebraicSpaceStackMap (w.evaluate y).val ∧
        (k ≫ Snd(s,s)) ≫ (m ≫ F) = R ≫ algebraicSpaceStackMap (w.evaluate x).val := by
  intro r z d ha eb gu hu γu D c δ l s θ m A ρ x y₀
  let I : (Rep t.T').obj ⟨op t.T'⟩ := ULift.up (Discrete.mk (𝟙 t.T'))
  let ept : (restrict (schemeStack t.T') d).obj I ≅ z.snd :=
    eqToIso (congrArg (fun u : V ⟶ t.T' => ULift.up (Discrete.mk u)) (Category.comp_id d))
  have he := hev
  unfold stableMapEvaluateFormula at he
  induction x using Quotient.inductionOn with | _ x => ?_
  induction y₀ using Quotient.inductionOn with | _ y₀ => ?_
  refine traceKernel_chart_pair_endpoints ha p t.g.left t.h' t.γ q r eb F ept x y₀ _ _ ?_ ?_
  · simp only [Iso.trans_assoc]
    exact (congrArg (fun z => z.down.as) (he x V (TestPoint R V).down.as)).symm
  · simp only [Iso.trans_assoc]
    exact (congrArg (fun z => z.down.as) (he y₀ V (TestPoint R V).down.as)).symm

end HodgeAtoms.Stack
