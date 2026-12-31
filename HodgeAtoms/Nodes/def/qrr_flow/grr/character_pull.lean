module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.total_operators
import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators.lof.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.character_dimension.transport
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.total_chow_group

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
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

/-- The Chern character of a bundle commutes with flat pullback on all rational Chow groups. -/
theorem qrrFlowGRRCharacterTotal_pull {X Y : StackOver B₀} (hX : IsSeparatedDMFiniteType X)
    (hY : IsSeparatedDMFiniteType Y) (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (d : ℕ) (hd : IsPureRelativeDimensionDMStacks f.left d)
    (E : StackFiniteLocallyFreeModule Y.X) (r : ℕ) (hr : ∀ x t, (E.pullback x).rank t = r) (l : ℕ)
    (z : CH[Y]) :
    qrrFlowGRRPull hX hY f hf d hd (qrrFlowGRRCharacterTotal hY E r hr l z) =
      qrrFlowGRRCharacterTotal hX (stackFiniteLocallyFree_pullback f.left E) r
        (stackFiniteLocallyFree_pullback_rank f.left E r hr) l (qrrFlowGRRPull hX hY f hf d hd z) := by
  have h : qrrFlowGRRPull hX hY f hf d hd ∘ₗ qrrFlowGRRCharacterTotal hY E r hr l =
      qrrFlowGRRCharacterTotal hX (stackFiniteLocallyFree_pullback f.left E) r
        (stackFiniteLocallyFree_pullback_rank f.left E r hr) l ∘ₗ qrrFlowGRRPull hX hY f hf d hd := by
    refine DirectSum.linearMap_ext ℚ fun m => LinearMap.ext fun γ => ?_
    simp only [LinearMap.comp_apply]
    rw [qrrFlowGRRCharacterTotal_lof, qrrFlowGRRPull_lof, qrrFlowGRRPull_lof,
      qrrFlowGRRCharacterTotal_lof, ← dmStackChernCharacter_flatPullback hY hX f d hf hd E r hr
        (stackFiniteLocallyFree_pullback_rank f.left E r hr) l m γ]
    exact (directSum_lof_cast (A := fun d => rationalChowGroup X.X d) (by omega) _).symm
  exact LinearMap.congr_fun h z

end HodgeAtoms
