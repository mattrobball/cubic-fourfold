module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_lift
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
public section

open CategoryTheory Opposite CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)

local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false in
local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β

local notation "B₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "ev(" Y "," n "," β "," i ")" =>
  ((evaluationProductMorphism Y n β).left ≫
    schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i) :
      (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶
      (schemeStack (SmoothProjectiveComplexVariety.over Y).left).toSchPseudofunctor)

set_option quotPrecheck false
local notation "obj(" X "," T ")" => (StackOver.X X).toSchPseudofunctor.obj ⟨op T⟩
local notation "app(" f "," T ")" => (Pseudofunctor.StrongTrans.app (Over.Hom.left f) ⟨op T⟩).toFunctor

/-- A functor between categories whose arrows are pairs of branch arrows is fully faithful if it acts by fully faithful functors on both branches up to natural isomorphism. -/
theorem qrrPairFull 
    {C N U X Y A B : Type 1} [Category.{0} C] [Category.{0} N] [Category.{0} U]
    [Category.{0} X] [Category.{0} Y] [Category.{0} A] [Category.{0} B]
    (z : C ⥤ N) (s : N ⥤ U) (l : U ⥤ A) (r : U ⥤ B)
    (x : C ⥤ X) (y : C ⥤ Y) (a : X ⥤ A) (b : Y ⥤ B)
    (hs : s.Faithful) (ha : a.Full ∧ a.Faithful) (hb : b.Full ∧ b.Faithful)
    (hC : ∀ v w : C, ∀ p : x.obj v ⟶ x.obj w, ∀ q : y.obj v ⟶ y.obj w,
      ∃! u : v ⟶ w, x.map u = p ∧ y.map u = q)
    (hU : ∀ v w : U, ∀ p : l.obj v ⟶ l.obj w, ∀ q : r.obj v ⟶ r.obj w,
      ∃! u : v ⟶ w, l.map u = p ∧ r.map u = q)
    (L : z ⋙ s ⋙ l ≅ x ⋙ a) (R : z ⋙ s ⋙ r ≅ y ⋙ b) :
    z.Full ∧ z.Faithful := by
  obtain ⟨ha,fa⟩ := ha
  obtain ⟨hb,fb⟩ := hb
  constructor
  · constructor
    intro v w f
    let g := L.inv.app v ≫ l.map (s.map f) ≫ L.hom.app w
    let k := R.inv.app v ≫ r.map (s.map f) ≫ R.hom.app w
    obtain ⟨u,⟨hx,hy⟩,_⟩ := hC v w (a.preimage g) (b.preimage k)
    refine ⟨u,s.map_injective ?_⟩
    apply (hU _ _ (l.map (s.map f)) (r.map (s.map f))).unique _ ⟨rfl,rfl⟩
    constructor
    · apply (cancel_mono (L.hom.app w)).mp
      have e := L.hom.naturality u
      simp only [Functor.comp_map, hx, Functor.map_preimage] at e
      rw [e]
      simp [g]
    · apply (cancel_mono (R.hom.app w)).mp
      have e := R.hom.naturality u
      simp only [Functor.comp_map, hy, Functor.map_preimage] at e
      rw [e]
      simp [k]
  · constructor
    intro v w f g e
    apply (hC v w (x.map g) (y.map g)).unique _ ⟨rfl,rfl⟩
    constructor
    · apply a.map_injective
      apply (cancel_epi (L.hom.app v)).mp
      exact (L.hom.naturality f).symm.trans (by
        simp only [Functor.comp_map,e]
        exact L.hom.naturality g)
    · apply b.map_injective
      apply (cancel_epi (R.hom.app v)).mp
      exact (R.hom.naturality f).symm.trans (by
        simp only [Functor.comp_map,e]
        exact R.hom.naturality g)

end HodgeAtoms
