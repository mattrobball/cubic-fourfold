module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_lift
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_lift
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_mono
import HodgeAtoms.Nodes.«def».qrr_flow.grr.postcomp_full
import HodgeAtoms.Nodes.«def».qrr_flow.grr.pair_full
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_vertical
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_object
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

variable {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over}
    {n : ℕ} {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n+1} {I : Finset (Fin n)} {d₁ d₂ : H₂(A)}
    (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂)
    {x₁ x₂ : H₂(F)} {e : OneNodeMarks (Fin.last I.card) (0 : Fin (Iᶜ.card+2)) ≃ Fin (n+1)}
    (C : OneNodeCut F x₁ x₂ β (Fin.last I.card) (0 : Fin (Iᶜ.card+2)) e)

set_option quotPrecheck false in
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

variable [AlgebraicGeometry.IsClosedImmersion j.left]
    {a : StackOver.Hom M(F,I.card+1,x₁) M(A,I.card+1,d₁)}
    {b : StackOver.Hom M(F,Iᶜ.card+2,x₂) M(A,Iᶜ.card+2,d₂)}
    (ha : QrrFlowGRRPostcomp j a) (hb : QrrFlowGRRPostcomp j b)
    (z : StackOver.Hom C.stack D.nodes)
    (L : Cell(C.stack.X,M(A,I.card+1,d₁).X;
        z.left.vcomp ((StackOver.twoFibreProductSnd D.post D.node).left.vcomp D.left.left),
        C.first.left.vcomp a.left))
    (R : Cell(C.stack.X,M(A,Iᶜ.card+2,d₂).X;
        z.left.vcomp ((StackOver.twoFibreProductSnd D.post D.node).left.vcomp D.right.left),
        C.second.left.vcomp b.left))

include L R ha hb in
/-- A lift of a cut with compatible branches is a closed immersion into the node stack. -/
theorem qrrCutClosed : Stack.IsClosedImmersion z.left := by
  suffices H : ∀ T : Scheme.{0}, app(z,T).Full ∧ app(z,T).Faithful by
    exact isClosedImmersion_of_proper_fullyFaithful D.nodes_dm C.stack_dm z
      (qrrCutProper D C z) (fun T => (H T).1) (fun T => (H T).2)
  intro T
  have h := (qrrPostcompFull D.isPost T).2
  exact qrrPairFull app(z,T) app(StackOver.twoFibreProductSnd D.post D.node,T)
    app(D.left,T) app(D.right,T) app(C.first,T) app(C.second,T) app(a,T) app(b,T)
    (TauCeti.Stack.twoFiberProduct.faithful_snd_app D.post.left D.node.left ⟨op T⟩)
    (qrrPostcompFull ha T) (qrrPostcompFull hb T) (qrrCutVertical C T)
    (qrrMatchingLift D.matched T)
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp L ⟨op T⟩))
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp R ⟨op T⟩))

include L R in
/-- A matching pair lifting the two ambient branches realizes the given family in the image of the cut. -/
theorem qrrCutImage (T : Scheme.{0}) (w : obj(D.nodes,T))
    (x : obj(M(F,I.card+1,x₁),T)) (y : obj(M(F,Iᶜ.card+2,x₂),T))
    (h : Nonempty (((ev(F,I.card+1,x₁,Fin.last I.card)).app ⟨op T⟩).toFunctor.obj x ≅
      ((ev(F,Iᶜ.card+2,x₂,0)).app ⟨op T⟩).toFunctor.obj y))
    (hl : Nonempty (app(a,T).obj x ≅ app(D.left,T).obj
      (app(StackOver.twoFibreProductSnd D.post D.node,T).obj w)))
    (hr : Nonempty (app(b,T).obj y ≅ app(D.right,T).obj
      (app(StackOver.twoFibreProductSnd D.post D.node,T).obj w))) :
    ∃ v : obj(C.stack,T), Nonempty (app(z,T).obj v ≅ w) := by
  obtain ⟨v,⟨i⟩,⟨j⟩⟩ := qrrCutObject C T x y h
  obtain ⟨l⟩ := hl
  obtain ⟨r⟩ := hr
  let s := StackOver.twoFibreProductSnd D.post D.node
  have h1 := (qrrPostcompFull D.isPost T).1
  have h2 := (qrrPostcompFull D.isPost T).2
  have : app(s,T).Full := TauCeti.Stack.twoFiberProduct.full_snd_app D.post.left D.node.left ⟨op T⟩
  have : app(s,T).Faithful := TauCeti.Stack.twoFiberProduct.faithful_snd_app D.post.left D.node.left ⟨op T⟩
  obtain ⟨u,-⟩ := (qrrMatchingLift D.matched T (app(s,T).obj (app(z,T).obj v)) (app(s,T).obj w)
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp L ⟨op T⟩)).app v ≪≫ app(a,T).mapIso i ≪≫ l).hom
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp R ⟨op T⟩)).app v ≪≫ app(b,T).mapIso j ≪≫ r).hom).exists
  exact ⟨v,⟨app(s,T).preimageIso (asIso u)⟩⟩

end HodgeAtoms
