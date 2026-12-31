module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_class
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
import HodgeAtoms.Nodes.def.qrr_flow.grr.boundary_lift
import HodgeAtoms.Nodes.def.chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
/-- The square of a scheme over the base. -/
local notation "sq(" Y ")" => Over.mk (pullback.fst (Over.hom Y) (Over.hom Y) ≫ Over.hom Y)
/-- The value of the stable maps at the mark `i`. -/
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))
/-- The map from the matched stack to `X` given by `x` on `P`. -/
local notation "matched(" test "," ι "," x "," X ")" =>
  ((show (StackOver.twoFibreProduct test ι).toOver ⟶ StackOver.toOver X from
    StackOver.twoFibreProductFst test ι ≫ x) : StackOver.Hom (StackOver.twoFibreProduct test ι) X)

/-- A pair of arrows of matched stable maps lifts to an arrow of the matching stack. -/
theorem matchingPairLift {Y : SmoothProjectiveComplexVariety} {β₁ β₂ : H₂(Y)}
    {n₁ n₂ : ℕ} {P Q : StackOver (Spec (.of ℂ))}
    (x : StackOver.Hom P M(Y,n₁,β₁)) (y : StackOver.Hom P M(Y,n₂,β₂))
    (hPcart : IsTwoCartesian x.left y.left M(Y,n₁,β₁).toBase M(Y,n₂,β₂).toBase)
    (test : StackOver.Hom P (schemeOverStack sq(Y.over)))
    (i : StackOver.Hom (schemeOverStack Y.over) (schemeOverStack sq(Y.over)))
    (hi : i.left = schemeStackMap (pullback.lift (𝟙 Y.over.left) (𝟙 Y.over.left) rfl))
    (j : StackOver.Hom Q (StackOver.twoFibreProduct test i)) (hj : j.left.IsFiberwiseEquiv)
    (x' : StackOver.Hom Q M(Y,n₁,β₁)) (y' : StackOver.Hom Q M(Y,n₂,β₂))
    (hx'cell : Nonempty (Cell(Q.X, M(Y,n₁,β₁).X; j.left.vcomp matched(test,i,x,M(Y,n₁,β₁)).left, x'.left)))
    (hy'cell : Nonempty (Cell(Q.X, M(Y,n₂,β₂).X; j.left.vcomp matched(test,i,y,M(Y,n₂,β₂)).left, y'.left)))
    (S : Scheme.{0}) (r t : Q.X.toSchPseudofunctor.obj ⟨op S⟩)
    (u : (x'.left.app ⟨op S⟩).toFunctor.obj r ⟶ (x'.left.app ⟨op S⟩).toFunctor.obj t)
    (v : (y'.left.app ⟨op S⟩).toFunctor.obj r ⟶ (y'.left.app ⟨op S⟩).toFunctor.obj t) :
    ∃ f : r ⟶ t, (x'.left.app ⟨op S⟩).toFunctor.map f = u ∧
      (y'.left.app ⟨op S⟩).toFunctor.map f = v := by
  obtain ⟨α⟩ := hx'cell
  obtain ⟨δ⟩ := hy'cell
  let J := (j.left.app ⟨op S⟩).toFunctor
  haveI : J.IsEquivalence := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp hj S
  let a := (α.hom.as.app ⟨op S⟩).toNatTrans
  let b := (δ.hom.as.app ⟨op S⟩).toNatTrans
  obtain ⟨w, ⟨hw, kw⟩, _⟩ := qrrMatchingLift hPcart S (J.obj r).fst (J.obj t).fst
    (a.app r ≫ u ≫ inv (a.app t)) (b.app r ≫ v ≫ inv (b.app t))
  have hi' : (i.left.app ⟨op S⟩).toFunctor.Full := by
    rw [hi]
    constructor
    intro A B f
    have h : A.down.as ≫ pullback.lift (𝟙 Y.over.left) (𝟙 Y.over.left)
        (show 𝟙 _ ≫ Y.over.hom = 𝟙 _ ≫ Y.over.hom from rfl) =
        B.down.as ≫ pullback.lift (𝟙 Y.over.left) (𝟙 Y.over.left)
          (show 𝟙 _ ≫ Y.over.hom = 𝟙 _ ≫ Y.over.hom from rfl) :=
      Discrete.Hom.eq f
    have hh : A.down.as = B.down.as := by
      simpa using congrArg (· ≫ pullback.fst Y.over.hom Y.over.hom) h
    exact ⟨Discrete.Hom.mk hh, Discrete.hom_eq⟩
  let z := (i.left.app ⟨op S⟩).toFunctor.preimage
    ((J.obj r).iso.inv ≫ (test.left.app ⟨op S⟩).toFunctor.map w ≫ (J.obj t).iso.hom)
  let d : J.obj r ⟶ J.obj t :=
    { fst := w, snd := z, w := HodgeAtoms.schemeStack_hom_subsingleton _ _ _ }
  obtain ⟨f, hf⟩ := J.map_surjective d
  have he : (J.map f).fst = w := congrArg CategoricalPullback.Hom.fst hf
  refine ⟨f, ?_, ?_⟩
  · apply (cancel_epi (a.app r)).mp
    refine (a.naturality f).symm.trans ?_
    change (x.left.app ⟨op S⟩).toFunctor.map (J.map f).fst ≫ a.app t = _
    rw [he, hw]
    simp
  · apply (cancel_epi (b.app r)).mp
    refine (b.naturality f).symm.trans ?_
    change (y.left.app ⟨op S⟩).toFunctor.map (J.map f).fst ≫ b.app t = _
    rw [he, kw]
    simp

end HodgeAtoms.Stack
