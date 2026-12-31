module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.total_operators
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marking_cycle
import all HodgeAtoms.Nodes.«def».qrr_flow.grr.total_operators
import all HodgeAtoms.Nodes.«def».qrr_flow.grr.marking_cycle
import all HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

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

/-- The character operator at the extra marking is that of the pulled back bundle. -/
theorem qrrFlowGRRExtraCharacter_eq (F : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(F))
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r) (l : ℕ) :
    let p := schemeStackMap (WidePullback.π (fun _ : Fin (n+1) => F.over.hom) 0)
    let ev := evaluationProductMorphism F (n+1) β
    qrrFlowGRRExtraCharacter F n β E r hr l = qrrFlowGRRCharacterTotal hM(F,n+1,β)
      (stackFiniteLocallyFree_pullback ev.left (stackFiniteLocallyFree_pullback p E)) r
      (stackFiniteLocallyFree_pullback_rank ev.left _ r
        (stackFiniteLocallyFree_pullback_rank p E r hr)) l := by
  intro p ev
  rfl

/-- A linear map of a difference with a conditional finite sum. -/
theorem qrrFlowGRRMapCorrected {X Y : Type*} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y]
    [Module ℚ Y] {n : ℕ} (U : X →ₗ[ℚ] Y) (a : X) (p : Prop) [Decidable p] (s : Fin n → X) :
    U (a - if p then ∑ i, s i else 0) = U a - if p then ∑ i, U (s i) else 0 := by
  by_cases h : p
  · simp only [h, ite_true, map_sub, map_sum]
  · simp only [h, ite_false, map_sub, map_zero]

/-- The cycle of the extra marking in terms of the operators on all rational Chow groups. -/
theorem qrrFlowGRRMarkingCycle_eq (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : H₂(F)) (stable : β ≠ 0 ∨ 3 ≤ n)
    (σ : ∀ i : Fin n, ForgettingMarkedSection F n β stable i)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r) (b : Fin n → ℕ) (j l : ℕ)
    (flat : IsFlatMorphismDMStacks fg(F,n,β,stable).left)
    (pure : IsPureRelativeDimensionDMStacks fg(F,n,β,stable).left 1)
    (hs : ∀ i, IsProperMorphismDMStacks hM(F,n,β) hM(F,n+1,β) (σ i).hom)
    (hp : IsProperMorphismDMStacks hM(F,n+1,β) hM(F,n,β) fg(F,n,β,stable)) :
    let x := ((List.finRange n).map fun i => stableMapPsiPowerTotal F n β i (b i)).prod
      (virtualFundamentalClass F n β).classes
    qrrFlowGRRMarkingCycle F n β stable σ E r hr b j l flat pure hs hp =
      qrrFlowGRRPush hM(F,n+1,β) hM(F,n,β) fg(F,n,β,stable) hp
        (qrrFlowGRRExtraCharacter F n β E r hr l
          (stableMapPsiPowerTotal F (n+1) β 0 j
              (qrrFlowGRRPull hM(F,n+1,β) hM(F,n,β) fg(F,n,β,stable) flat 1 pure x) -
            (if 1 ≤ j then ∑ i, qrrFlowGRRPush hM(F,n,β) hM(F,n+1,β) (σ i).hom (hs i)
              (stableMapPsiPowerTotal F n β i (j-1) x) else 0))) := by
  intro x
  unfold qrrFlowGRRMarkingCycle
  exact (qrrFlowGRRMapCorrected ((qrrFlowGRRPush hM(F,n+1,β) hM(F,n,β) fg(F,n,β,stable) hp).comp
    (qrrFlowGRRExtraCharacter F n β E r hr l)) _ (1 ≤ j) _).symm

/-- The contribution of a node vanishes when the character at the node does. -/
theorem QrrFlowGRRNodeDatum.term_eq_zero {F A : SmoothProjectiveComplexVariety}
    {j : F.over ⟶ A.over} {n : ℕ} {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1} {I : Finset (Fin n)}
    {d₁ d₂ : H₂(A)} (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r)
    (flat : IsFlatMorphismDMStacks fg(F,n+1,β,stable).left)
    (pure : IsPureRelativeDimensionDMStacks fg(F,n+1,β,stable).left 1) (l a c : ℕ)
    (h : qrrFlowGRRCharacterTotal (twoFibreProduct_dmFiniteType D.hU hM(A,n+2,d₁+d₂)
        hM(F,n+2,β) D.node D.post) (stackFiniteLocallyFree_pullback D.nodeValue E) r
      (stackFiniteLocallyFree_pullback_rank D.nodeValue E r hr) l = 0) :
    D.term E r hr flat pure l a c = 0 := by
  unfold QrrFlowGRRNodeDatum.term
  dsimp only
  rw [h, zero_mul, LinearMap.zero_comp, LinearMap.comp_zero]

end HodgeAtoms
