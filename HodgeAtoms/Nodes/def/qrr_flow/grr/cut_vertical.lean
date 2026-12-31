module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_lift
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».qrr_flow.grr.pair_full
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

/-- A pair of arrows between the two pieces of a stable-map cut lifts uniquely to an arrow of the cut. -/
theorem qrrCutVertical {F : SmoothProjectiveComplexVariety}
    {n : ℕ} {β : H₂(F)} {I : Finset (Fin n)}
    {x₁ x₂ : H₂(F)} {e : OneNodeMarks (Fin.last I.card) (0 : Fin (Iᶜ.card+2)) ≃ Fin (n+1)}
    (C : OneNodeCut F x₁ x₂ β (Fin.last I.card) (0 : Fin (Iᶜ.card+2)) e)
    (T : Scheme.{0}) (x y : obj(C.stack,T))
    (l : app(C.first,T).obj x ⟶ app(C.first,T).obj y)
    (r : app(C.second,T).obj x ⟶ app(C.second,T).obj y) :
    ∃! f : x ⟶ y, app(C.first,T).map f = l ∧ app(C.second,T).map f = r := by
  let p := StackOver.twoFibreProductFst C.test C.ι
  have hi := ((isStackRegularClosedImmersionOfCodimension_iff _ _).mp C.regular).1
  obtain ⟨hf,hu⟩ := isClosedImmersion_fibrewise_fullyFaithful C.ι.left hi T
  have : app(p,T).Full := TauCeti.Stack.twoFiberProduct.full_fst_app C.test.left C.ι.left ⟨op T⟩
  have : app(p,T).Faithful := TauCeti.Stack.twoFiberProduct.faithful_fst_app C.test.left C.ι.left ⟨op T⟩
  obtain ⟨u,he,huniq⟩ := qrrMatchingLift C.product T (app(p,T).obj x) (app(p,T).obj y) l r
  obtain ⟨f,hf⟩ := app(p,T).map_surjective u
  subst u
  exact ⟨f,he,fun g hg => app(p,T).map_injective (huniq _ hg)⟩

end HodgeAtoms
