module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.boundary_cycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class

public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "dimY(" Y ")" => TopologicalSpace.dim (SmoothProjectiveComplexVariety.over Y).left
local notation "coord(" Y "," n "," r ")" => (Over.homMk (WidePullback.π (fun _ : Fin n =>
  (SmoothProjectiveComplexVariety.over Y).hom) r) (WidePullback.π_arrow (fun _ : Fin n =>
  (SmoothProjectiveComplexVariety.over Y).hom) r) :
    schemePower (SmoothProjectiveComplexVariety.over Y) n ⟶ SmoothProjectiveComplexVariety.over Y)
/-- The values of the two pieces. -/
local notation "values(" Y "," n₁ "," n₂ ")" =>
  Over.mk (pullback.fst (schemePower (SmoothProjectiveComplexVariety.over Y) n₁).hom
    (schemePower (SmoothProjectiveComplexVariety.over Y) n₂).hom ≫
      (schemePower (SmoothProjectiveComplexVariety.over Y) n₁).hom)
/-- The values that agree at the node. -/
local notation "matching(" Y "," n₁ "," n₂ "," i₁ "," i₂ ")" =>
  Over.mk (pullback.fst (coord(Y,n₁,i₁)).left (coord(Y,n₂,i₂)).left ≫
    ((coord(Y,n₁,i₁)).left ≫ (SmoothProjectiveComplexVariety.over Y).hom))
/-- The map from the matched stack to `X` given by `x` on `P`. -/
local notation "matched(" test "," ι "," x "," X ")" =>
  ((show (StackOver.twoFibreProduct test ι).toOver ⟶ StackOver.toOver X from
    StackOver.twoFibreProductFst test ι ≫ x) : StackOver.Hom (StackOver.twoFibreProduct test ι) X)

/-- **The stable maps cut at one node.** Pairs of stable maps of classes `β₁` and `β₂` whose values at the
marks `i₁` and `i₂` agree, as the inverse image of the matching locus in the product of the two
stable-map stacks, with the proper map to the stable maps of class `β` that glues the two curves at
these marks. -/
structure OneNodeCut (Y : SmoothProjectiveComplexVariety) (β₁ β₂ β : H₂(Y)) {n₁ n₂ k : ℕ}
    (i₁ : Fin n₁) (i₂ : Fin n₂) (e : OneNodeMarks i₁ i₂ ≃ Fin k) where
  left_dm : IsSeparatedDMFiniteType M(Y,n₁,β₁)
  right_dm : IsSeparatedDMFiniteType M(Y,n₂,β₂)
  target_dm : IsSeparatedDMFiniteType M(Y,k,β)
  /-- The product of the two stable-map stacks. -/
  P : StackOver (Spec (.of ℂ))
  product_dm : IsSeparatedDMFiniteType P
  x : StackOver.Hom P M(Y,n₁,β₁)
  y : StackOver.Hom P M(Y,n₂,β₂)
  product : IsTwoCartesian x.left y.left M(Y,n₁,β₁).toBase M(Y,n₂,β₂).toBase
  values_dm : IsSeparatedDMFiniteType (schemeOverStack values(Y,n₁,n₂))
  matching_dm : IsSeparatedDMFiniteType (schemeOverStack matching(Y,n₁,n₂,i₁,i₂))
  /-- The values at all marks. -/
  test : StackOver.Hom P (schemeOverStack values(Y,n₁,n₂))
  /-- The matching locus. -/
  ι : StackOver.Hom (schemeOverStack matching(Y,n₁,n₂,i₁,i₂)) (schemeOverStack values(Y,n₁,n₂))
  regular : IsStackRegularClosedImmersionOfCodimension dimY(Y) ι.left
  inclusion : ι.left = schemeStackMap (pullback.lift
    (pullback.fst (coord(Y,n₁,i₁)).left (coord(Y,n₂,i₂)).left)
    (pullback.snd (coord(Y,n₁,i₁)).left (coord(Y,n₂,i₂)).left) (by
      rw [← Over.w (coord(Y,n₁,i₁)), ← Over.w (coord(Y,n₂,i₂)), ← Category.assoc, pullback.condition,
        Category.assoc]))
  test_proper : IsProperMorphismDMStacks product_dm values_dm test
  value_left : (test.left ≫ schemeStackMap (pullback.fst (schemePower Y.over n₁).hom
      (schemePower Y.over n₂).hom) :
    P.X.toSchPseudofunctor ⟶ (schemeStack (schemePower Y.over n₁).left).toSchPseudofunctor) ≅
      x.left ≫ (evaluationProductMorphism Y n₁ β₁).left
  value_right : (test.left ≫ schemeStackMap (pullback.snd (schemePower Y.over n₁).hom
      (schemePower Y.over n₂).hom) :
    P.X.toSchPseudofunctor ⟶ (schemeStack (schemePower Y.over n₂).left).toSchPseudofunctor) ≅
      y.left ≫ (evaluationProductMorphism Y n₂ β₂).left
  /-- The gluing map. -/
  p : StackOver.Hom (StackOver.twoFibreProduct test ι) M(Y,k,β)
  proper : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType matching_dm values_dm product_dm ι test)
    target_dm p
  glue : OneNodeCutGluing Y i₁ i₂ e matched(test,ι,x,M(Y,n₁,β₁)) matched(test,ι,y,M(Y,n₂,β₂)) p

namespace OneNodeCut
variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
  {e : OneNodeMarks i₁ i₂ ≃ Fin k}

/-- The expected dimension of the cut stack. -/
abbrev dim (Y : SmoothProjectiveComplexVariety) (β₁ β₂ : H₂(Y)) (n₁ n₂ : ℕ) : ℤ :=
  descendantCycleDim Y n₁ (fun _ => 0) β₁ + descendantCycleDim Y n₂ (fun _ => 0) β₂ - (dimY(Y) : ℤ)

/-- The refined Gysin pullback, along the matching locus, of the product of the two virtual classes. -/
abbrev splitClass (C : OneNodeCut Y β₁ β₂ β i₁ i₂ e) :
    rationalChowGroup (StackOver.twoFibreProduct C.test C.ι).X (dim Y β₁ β₂ n₁ n₂) :=
  refinedGysin C.matching_dm C.values_dm C.product_dm C.ι C.test dimY(Y) C.regular
    (descendantCycleDim Y n₁ (fun _ => 0) β₁ + descendantCycleDim Y n₂ (fun _ => 0) β₂)
    ((bigJFixed_chow_product C.left_dm C.right_dm C.product_dm C.x C.y C.product
      (descendantCycleDim Y n₁ (fun _ => 0) β₁) (descendantCycleDim Y n₂ (fun _ => 0) β₂)).exists.choose
      (virtualFundamentalClass Y n₁ β₁ _) (virtualFundamentalClass Y n₂ β₂ _))

/-- The image of a class of the cut stack under the gluing map, placed in its degree. -/
abbrev push (C : OneNodeCut Y β₁ β₂ β i₁ i₂ e)
    (c : rationalChowGroup (StackOver.twoFibreProduct C.test C.ι).X (dim Y β₁ β₂ n₁ n₂)) :
    ∀ m : ℤ, rationalChowGroup M(Y,k,β).X m :=
  Pi.single (dim Y β₁ β₂ n₁ n₂) (chowProperPushforward ℂ _
    (twoFibreProduct_dmFiniteType C.matching_dm C.values_dm C.product_dm C.ι C.test) C.target_dm
    C.p C.proper c)

end OneNodeCut

end HodgeAtoms
