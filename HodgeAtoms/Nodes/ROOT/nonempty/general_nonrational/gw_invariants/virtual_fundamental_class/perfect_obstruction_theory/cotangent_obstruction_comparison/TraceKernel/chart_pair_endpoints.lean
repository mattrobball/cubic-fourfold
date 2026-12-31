module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_pair_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.lift_pair_point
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

/-- For two lifts, choose representatives of both restricted classes. The
diagonal square in the difference of the first lift and the second has
the evaluation of the second lift first and of the first lift second. -/
theorem traceKernel_chart_pair_endpoints
    {X S C : StackInGroupoids.{u}} {T T' U U' : Scheme.{u}} {i : T ⟶ T'} {j : U ⟶ U'}
    {a : U ⟶ T} {b : U' ⟶ T'} (w : a ≫ i = j ≫ b) (p : StackInGroupoids.Hom X S)
    (g : Rep T ⟶ X.toSchPseudofunctor) (h : Rep T' ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h) (q : StackInGroupoids.Hom C S)
    (r : Rep U' ⟶ (twoFibreProductStack q h).toSchPseudofunctor)
    (eb : r ≫ Snd(q,h) ≅ schemeStackMap b)
    {Y : Scheme.{u}} (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    :
    let gu : Rep U ⟶ X.toSchPseudofunctor := schemeStackMap a ≫ g
    let hu : Rep U' ⟶ S.toSchPseudofunctor := schemeStackMap b ≫ h
    let γu := squareZeroLiftingCellPullback (X := X) (S := S) (i := i) (j := j) (a := a) (b := b) w p g h γ
    let D := squareZeroLiftCategory j p (TestPoint gu U) (TestPoint hu U')
      (squareZeroFibreComparison (X := X) (S := S) (T := U) (T' := U') j p gu hu γu)
    let I : (Rep T').obj ⟨op T'⟩ := ULift.up (Discrete.mk (𝟙 T'))
    let z := TestPoint r U'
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
    let A := LiftOf i p g h γ T T'
    let ρ := squareZeroLiftClassesPullback (X := X) (S := S) w p g h γ
    let point (x : A.α) :=
      let η := (CategoricalPullback.π₂ (component p T) (restrict S i)).mapIso x.iso
      let β := (Cat.Hom.toNatIso (p.naturality b.op.toLoc)).app x.fst ≪≫
        (restrict S b).mapIso η ≪≫ ((Cat.Hom.toNatIso (h.naturality b.op.toLoc)).app I).symm
      (⟨(restrict X b).obj x.fst, z.fst, β ≪≫ (component h U').mapIso ept ≪≫ z.iso.symm⟩ :
        CategoricalPullback (component p U') (component q U'))
    ∀ (x y : A.α) (u v : Rep U' ⟶ Rep Y),
      (TestPoint u U').down.as = ((component F U').obj (point x)).down.as →
      (TestPoint v U').down.as = ((component F U').obj (point y)).down.as →
      ∃ x' y' : D.α,
        ρ (Quotient.mk (isIsomorphicSetoid A.α) x) = Quotient.mk (isIsomorphicSetoid D.α) x' ∧
        ρ (Quotient.mk (isIsomorphicSetoid A.α) y) = Quotient.mk (isIsomorphicSetoid D.α) y' ∧
        let k := (squareZeroBaseChangedLiftPairSquare_exists (X := X) (S := S) j p gu hu γu y' x').choose
        (k ≫ Fst(s,s)) ≫ (m ≫ F) = v ∧ (k ≫ Snd(s,s)) ≫ (m ≫ F) = u := by
  intro gu hu γu D I z c δ l s θ m ept A ρ point x y u v hx hy
  obtain ⟨x', h₁, ex⟩ := traceKernel_chart_pair_projection w p g h γ q r eb F x ept
  obtain ⟨y', h₂, ey⟩ := traceKernel_chart_pair_projection w p g h γ q r eb F y ept
  refine ⟨x', y', h₁, h₂, ?_⟩
  intro k
  obtain ⟨⟨e₁, -⟩, ⟨e₂, -⟩⟩ :=
    liftPairSquare_points (X := X) (S := S) j p gu hu γu y' x' _ _ rfl HEq.rfl
  exact ⟨ey (k ≫ Fst(s,s)) e₁ v hy, ex (k ≫ Snd(s,s)) e₂ u hx⟩

end HodgeAtoms.Stack
