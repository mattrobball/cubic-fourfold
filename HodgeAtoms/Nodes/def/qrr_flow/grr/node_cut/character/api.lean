module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut
import HodgeAtoms.Nodes.«def».qrr_flow.grr.character_pull
import all HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut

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

/-- The characters at a node commute with flat pullback. -/
theorem qrrFlowGRRNodeCharacter_pull {X Y : StackOver B₀} (hX : IsSeparatedDMFiniteType X)
    (hY : IsSeparatedDMFiniteType Y) (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (d : ℕ) (hd : IsPureRelativeDimensionDMStacks f.left d)
    (E P₁ P₂ : StackFiniteLocallyFreeModule Y.X) (r : ℕ) (hr : ∀ x t, (E.pullback x).rank t = r)
    (h₁ : ∀ x t, (P₁.pullback x).rank t = 1) (h₂ : ∀ x t, (P₂.pullback x).rank t = 1) (l a c : ℕ)
    (z : CH[Y]) :
    qrrFlowGRRPull hX hY f hf d hd (qrrFlowGRRNodeCharacter hY E P₁ P₂ r hr h₁ h₂ l a c z) =
      qrrFlowGRRNodeCharacter hX (stackFiniteLocallyFree_pullback f.left E)
        (stackFiniteLocallyFree_pullback f.left P₁) (stackFiniteLocallyFree_pullback f.left P₂) r
        (stackFiniteLocallyFree_pullback_rank f.left E r hr)
        (stackFiniteLocallyFree_pullback_rank f.left P₁ 1 h₁)
        (stackFiniteLocallyFree_pullback_rank f.left P₂ 1 h₂) l a c
        (qrrFlowGRRPull hX hY f hf d hd z) := by
  let p := qrrFlowGRRPull hX hY f hf d hd
  have pow : ∀ (P : StackFiniteLocallyFreeModule Y.X) (h : ∀ x t, (P.pullback x).rank t = 1) (b : ℕ)
      (w : CH[Y]), p ((qrrFlowGRRCharacterTotal hY P 1 h 1 ^ b) w) =
        (qrrFlowGRRCharacterTotal hX (stackFiniteLocallyFree_pullback f.left P) 1
          (stackFiniteLocallyFree_pullback_rank f.left P 1 h) 1 ^ b) (p w) := fun P h b w =>
    (LinearMap.congr_fun (Module.End.commute_pow_left_of_commute
      (LinearMap.ext fun v => (qrrFlowGRRCharacterTotal_pull hX hY f hf d hd P 1 h 1 v).symm) b) w).symm
  unfold qrrFlowGRRNodeCharacter
  rw [mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
    qrrFlowGRRCharacterTotal_pull]
  exact congrArg _ ((pow P₁ h₁ a _).trans (congrArg _ (pow P₂ h₂ c z)))

end HodgeAtoms
