module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.restricted_lift_point.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_evaluation_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.point_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.scheme_stack_map_preimage
import HodgeAtoms.Nodes.def.stack_layer.discrete_hom_composition.homOfStrongTrans_app
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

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

/-- An endpoint of the pulled pair of lifts, identified at the identity
point of the thickened chart, evaluates to the corresponding scheme map. -/
theorem traceKernel_chart_pair_projection
    {X S C : StackInGroupoids.{u}} {T T' U U' : Scheme.{u}} {i : T ⟶ T'} {j : U ⟶ U'}
    {a : U ⟶ T} {b : U' ⟶ T'} (w : a ≫ i = j ≫ b) (p : StackInGroupoids.Hom X S)
    (g : Rep T ⟶ X.toSchPseudofunctor) (h : Rep T' ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h) (q : StackInGroupoids.Hom C S)
    (r : Rep U' ⟶ (twoFibreProductStack q h).toSchPseudofunctor)
    (eb : r ≫ Snd(q,h) ≅ schemeStackMap b)
    {Y : Scheme.{u}} (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (x : LiftOf i p g h γ T T') :
    let gu : Rep U ⟶ X.toSchPseudofunctor := schemeStackMap a ≫ g
    let hu : Rep U' ⟶ S.toSchPseudofunctor := schemeStackMap b ≫ h
    let γu := squareZeroLiftingCellPullback (X := X) (S := S) (i := i) (j := j) (a := a) (b := b) w p g h γ
    let D := squareZeroLiftCategory j p (TestPoint gu U) (TestPoint hu U')
      (squareZeroFibreComparison (X := X) (S := S) (T := U) (T' := U') j p gu hu γu)
    let I : (Rep T').obj ⟨op T'⟩ := ULift.up (Discrete.mk (𝟙 T'))
    let z := TestPoint r U'
    let η := (CategoricalPullback.π₂ (component p T) (restrict S i)).mapIso x.iso
    let β := (Cat.Hom.toNatIso (p.naturality b.op.toLoc)).app x.fst ≪≫
      (restrict S b).mapIso η ≪≫ ((Cat.Hom.toNatIso (h.naturality b.op.toLoc)).app I).symm
    let c := r ≫ Fst(q,h)
    let δ : c ≫ q ≅ hu := (α_ r _ _) ≪≫
      Bicategory.whiskerLeftIso r (twoFibreProductComm q h) ≪≫
      (α_ r _ _).symm ≪≫ Bicategory.whiskerRightIso eb h
    let l := Fst(p,hu)
    let s := Snd(p,hu)
    let θ : l ≫ p ≅ (s ≫ c) ≫ q :=
      twoFibreProductComm p hu ≪≫ Bicategory.whiskerLeftIso s δ.symm ≪≫ (α_ s c q).symm
    let m := twoFibreProductLift.{u,u+1,u,u+1} p q l (s ≫ c) θ
    ∀ (ept : (restrict (schemeStack T') b).obj I ≅ z.snd),
    let v : CategoricalPullback (component p U') (component q U') :=
      ⟨(restrict X b).obj x.fst, z.fst, β ≪≫ (component h U').mapIso ept ≪≫ z.iso.symm⟩
    ∃ y : D.α, squareZeroLiftClassesPullback (X := X) (S := S) (i := i) (j := j) (a := a) (b := b) w p g h γ
        (Quotient.mk (isIsomorphicSetoid (LiftOf i p g h γ T T').α) x) =
          Quotient.mk (isIsomorphicSetoid D.α) y ∧
        ∀ (k : Rep U' ⟶ (twoFibreProductStack p hu).toSchPseudofunctor)
          (_ : TestPoint k U' ≅ squareZeroBaseChangedLiftPoint (X := X) (S := S) j p gu hu γu y)
          (u : Rep U' ⟶ Rep Y), (TestPoint u U').down.as = ((component F U').obj v).down.as →
          k ≫ (m ≫ F) = u := by
  intro gu hu γu D I z η β c δ l s θ m ept v
  obtain ⟨y, hy, hpt⟩ := traceKernel_restricted_lift_point w p g h γ x
  refine ⟨y, hy, ?_⟩
  intro k hk u hu'
  have hval := traceKernel_chart_evaluation_point p q h r b eb x.fst η ept
  have hx : (component m U').obj (squareZeroBaseChangedLiftPoint (X := X) (S := S) j p gu hu γu y) = v :=
    by
      refine (congrArg (component m U').obj hpt).trans ?_
      simp only [Iso.trans_assoc] at hval
      simp only [v, β, Iso.trans_assoc]
      exact hval
  have h₀ : (TestPoint (k ≫ (m ≫ F)) U').down.as = (TestPoint u U').down.as := by
    exact (schemeStack_point_eq_of_iso_gen F (((component m U').mapIso hk) ≪≫ eqToIso hx)).trans hu'.symm
  have ht (d : Rep U' ⟶ Rep Y) :
      schemeStackMap (TestPoint d U').down.as = d := by
    let f := homOfStrongTrans (X := yoneda.obj U') (Y := yoneda.obj Y) d
    have he : yoneda.preimage f = (TestPoint d U').down.as := by
      have hh := congrArg (fun k => k.app (op U') (𝟙 U')) (yoneda.map_preimage f)
      change 𝟙 U' ≫ yoneda.preimage f = f.app (op U') (𝟙 U') at hh
      rw [Category.id_comp] at hh
      exact hh.trans (homOfStrongTrans_app (X := yoneda.obj U') (Y := yoneda.obj Y) d (op U') (𝟙 U'))
    rw [← he]
    exact schemeStackMap_preimage_homOfStrongTrans d
  exact (ht _).symm.trans ((congrArg schemeStackMap h₀).trans (ht u))

end HodgeAtoms.Stack
