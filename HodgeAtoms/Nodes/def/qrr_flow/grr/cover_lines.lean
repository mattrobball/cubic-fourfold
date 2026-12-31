module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.dualizing_line
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_cover
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators
public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionStructureSheaf
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square

/-! # Lines and node pieces of a scheme cover -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Stacks.Chow Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "hM(" Y "," n "," β ")" => stableMapDMRealization_dm Y n β
set_option quotPrecheck false in
local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β
set_option quotPrecheck false in
local notation "h(" U ")" =>
  (StackOver.mk (schemeStack (Comma.left U)) (schemeStackMap (Comma.hom U)) : StackOver B₀)

/-- The bundle `B` on `C` gives the pullback of the line `L` along `φ`. -/
structure QrrFlowGRRPullbackLine {C X : StackOver B₀} (φ : StackOver.Hom C X)
    (hC : IsSeparatedDMFiniteType C) (hX : IsSeparatedDMFiniteType X)
    (L : SheafOfModules.{1} (structureSheaf X.X.toSchPseudofunctor))
    (B : StackFiniteLocallyFreeModule C.X) : Prop where
  iso : Nonempty (stackFiniteLocallyFree_toEtale B ≅
    rationalSectionPullbackTarget φ.left hC.1 hX.1 L)

/-- The scheme `Z` in the ambient curve of a cover is the locus of the nodes of one splitting type,
and `L₁`, `L₂` are the tangent lines of the two branches there. -/
structure QrrFlowGRRNodePiece {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over} {n : ℕ}
    {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1} {δ : H₂(A)} (c : QrrFlowGRRCover F A j n β stable δ)
    {I : Finset (Fin n)} {d₁ d₂ : H₂(A)} (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂)
    (h : d₁ + d₂ = δ) {Z : Scheme.{0}} (inc : Z ⟶ c.ambientCurve.left) (L₁ L₂ : Z.Modules) : Prop where
  exists_map : ∃ u : (schemeStack Z).toSchPseudofunctor ⟶ D.U.X.toSchPseudofunctor,
    IsTwoCartesian u (schemeStackMap inc) D.node.left
      (cast (by rw [h]) c.ambientMap : StackOver.Hom h(c.ambientCurve) M(A,n+2,d₁+d₂)).left ∧
    Nonempty (L₁ ≅ dualSheaf ((stackFiniteLocallyFree_pullback (u ≫ D.left.left)
      D.lineLeft).pullback ⟨Z, ⟨⟨𝟙 Z⟩⟩⟩).obj) ∧
    Nonempty (L₂ ≅ dualSheaf ((stackFiniteLocallyFree_pullback (u ≫ D.right.left)
      D.lineRight).pullback ⟨Z, ⟨⟨𝟙 Z⟩⟩⟩).obj)

end HodgeAtoms
