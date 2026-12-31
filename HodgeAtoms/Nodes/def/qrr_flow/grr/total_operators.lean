module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "B₀" => Spec (CommRingCat.of ℂ)

/-- Proper pushforward on all rational Chow groups of a stack. -/
def qrrFlowGRRPush {X Y : StackOver B₀} (hX : IsSeparatedDMFiniteType X)
    (hY : IsSeparatedDMFiniteType Y) (f : StackOver.Hom X Y)
    (hf : IsProperMorphismDMStacks hX hY f) : CH[X] →ₗ[ℚ] CH[Y] :=
  DirectSum.toModule ℚ ℤ _ fun m =>
    (DirectSum.lof ℚ ℤ _ m).comp (chowProperPushforward ℂ m hX hY f hf)

/-- Flat pullback of relative dimension `d` on all rational Chow groups of a stack. -/
def qrrFlowGRRPull {X Y : StackOver B₀} (hX : IsSeparatedDMFiniteType X)
    (hY : IsSeparatedDMFiniteType Y) (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (d : ℕ) (hd : IsPureRelativeDimensionDMStacks f.left d) : CH[Y] →ₗ[ℚ] CH[X] :=
  DirectSum.toModule ℚ ℤ _ fun m =>
    (DirectSum.lof ℚ ℤ _ (m + (d : ℤ))).comp (rationalChowFlatPullback hX hY f hf d hd m)

/-- The degree `l` part of the Chern character of a bundle `E` on `F` at the extra marking. -/
def qrrFlowGRRExtraCharacter (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r) (l : ℕ) :
    Module.End ℚ CH[stableMapDMRealization F (n+1) β] :=
  let p := schemeStackMap (WidePullback.π (fun _ : Fin (n+1) => F.over.hom) 0)
  let ev := evaluationProductMorphism F (n+1) β
  qrrFlowGRRCharacterTotal (stableMapDMRealization_dm F (n+1) β)
    (stackFiniteLocallyFree_pullback ev.left (stackFiniteLocallyFree_pullback p E)) r
    (stackFiniteLocallyFree_pullback_rank ev.left _ r (stackFiniteLocallyFree_pullback_rank p E r hr)) l

end HodgeAtoms
