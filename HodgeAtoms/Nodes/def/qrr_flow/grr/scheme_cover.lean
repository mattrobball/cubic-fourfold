module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.total_operators
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "hM(" Y "," n "," β ")" => stableMapDMRealization_dm Y n β
set_option quotPrecheck false in
local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β
set_option quotPrecheck false in
local notation "fg(" F "," n "," β "," s ")" =>
  (actualStabilizationStableRange F n β s).2.val.2.1
set_option quotPrecheck false in
local notation "h(" U ")" =>
  (StackOver.mk (schemeStack (Comma.left U)) (schemeStackMap (Comma.hom U)) : StackOver B₀)

/-- A scheme over the stable maps to `F` on which rational Chow classes can be tested, with the
universal curve over it, inside a smooth scheme over the stable maps to an ambient variety `A` of
class `d`, whose universal curve is embedded in a projective space. -/
structure QrrFlowGRRCover (F A : SmoothProjectiveComplexVariety) (j : F.over ⟶ A.over) (n : ℕ)
    (β : H₂(F)) (stable : β ≠ 0 ∨ 3 ≤ n + 1) (d : H₂(A)) where
  /-- The scheme over the stable maps to `F`. -/
  base : Over B₀
  /-- The universal curve over `base`. -/
  curve : Over B₀
  /-- The smooth scheme over the stable maps to `A`. -/
  ambientBase : Over B₀
  /-- The universal curve over `ambientBase`. -/
  ambientCurve : Over B₀
  hbase : IsSeparatedDMFiniteType h(base)
  hcurve : IsSeparatedDMFiniteType h(curve)
  hambientBase : IsSeparatedDMFiniteType h(ambientBase)
  hambientCurve : IsSeparatedDMFiniteType h(ambientCurve)
  smoothBase : Smooth ambientBase.hom
  smoothCurve : Smooth ambientCurve.hom
  proj : curve ⟶ base
  ambientProj : ambientCurve ⟶ ambientBase
  incBase : base ⟶ ambientBase
  incCurve : curve ⟶ ambientCurve
  closed : AlgebraicGeometry.IsClosedImmersion incBase.left
  pull : IsPullback incCurve.left proj.left ambientProj.left incBase.left
  /-- The map from `base` to the stable maps to `F`. -/
  chart : StackOver.Hom h(base) M(F,n+1,β)
  /-- The relative dimension of the chart. -/
  dim : ℕ
  flat : IsFlatMorphismDMStacks chart.left
  pure : IsPureRelativeDimensionDMStacks chart.left dim
  injective : Function.Injective (qrrFlowGRRPull hbase hM(F,n+1,β) chart flat dim pure)
  /-- The map of universal curves. -/
  map : StackOver.Hom h(curve) M(F,n+2,β)
  /-- The projection of the universal curve as a map of stacks. -/
  stackProj : StackOver.Hom h(curve) h(base)
  stackProj_left : stackProj.left = schemeStackMap proj.left
  flatProj : IsFlatMorphismDMStacks stackProj.left
  pureProj : IsPureRelativeDimensionDMStacks stackProj.left 1
  properProj : IsProperMorphismDMStacks hcurve hbase stackProj
  square : IsTwoCartesian map.left stackProj.left fg(F,n+1,β,stable).left chart.left
  /-- The map from `ambientBase` to the stable maps to `A`. -/
  ambientChart : StackOver.Hom h(ambientBase) M(A,n+1,d)
  ambientFlat : IsFlatMorphismDMStacks ambientChart.left
  /-- The map of universal curves over the stable maps to `A`. -/
  ambientMap : StackOver.Hom h(ambientCurve) M(A,n+2,d)
  ambientMapFlat : IsFlatMorphismDMStacks ambientMap.left
  ambientSquare : ∀ s : d ≠ 0 ∨ 3 ≤ n + 1, IsTwoCartesian ambientMap.left
    (schemeStackMap ambientProj.left) fg(A,n+1,d,s).left ambientChart.left
  /-- Composition with `j`. -/
  post : StackOver.Hom M(F,n+2,β) M(A,n+2,d)
  isPost : QrrFlowGRRPostcomp j post
  map_post : Nonempty ((show (schemeStack curve.left).toSchPseudofunctor ⟶
      M(A,n+2,d).X.toSchPseudofunctor from map.left ≫ post.left) ≅
    (schemeStackMap incCurve.left : (schemeStack curve.left).toSchPseudofunctor ⟶
      (schemeStack ambientCurve.left).toSchPseudofunctor) ≫ ambientMap.left)
  /-- The dimension of the projective space in which the curve is embedded. -/
  codim : ℕ
  /-- The embedding of the ambient curve in a projective space over its base. -/
  embed : ambientCurve.left ⟶ Stacks.AlgebraicGeometry.projectiveSpaceOver (codim+1) ambientBase.left
  embed_closed : AlgebraicGeometry.IsClosedImmersion embed
  embed_proj : embed ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver (codim+1) ambientBase.left ↘
    ambientBase.left) = ambientProj.left

end HodgeAtoms
