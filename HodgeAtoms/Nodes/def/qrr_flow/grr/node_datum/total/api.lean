module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.total_gysin
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum.cotangent_rank.api
import all HodgeAtoms.Nodes.«def».qrr_flow.grr.total_operators
import all HodgeAtoms.Nodes.«def».qrr_flow.grr.total_gysin
import all HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators
import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators.lof.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum.api

public section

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
local notation "fg(" F "," n "," β "," s ")" =>
  (actualStabilizationStableRange F n β s).2.val.2.1

variable {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over}
    {n : ℕ} {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1} {I : Finset (Fin n)} {d₁ d₂ : H₂(A)}
    (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r)

/-- The operator of a node datum applied to a class: pull back to the curve, apply the Gysin map of
the node, the characters at the node, and push forward. -/
theorem QrrFlowGRRNodeDatum.term_apply
    (flat : IsFlatMorphismDMStacks fg(F,n+1,β,stable).left)
    (pure : IsPureRelativeDimensionDMStacks fg(F,n+1,β,stable).left 1) (l a c : ℕ)
    (hZ : IsSeparatedDMFiniteType (StackOver.twoFibreProduct D.post D.node)) (y : CH[M(F,n+1,β)]) :
    D.term E r hr flat pure l a c y =
      qrrFlowGRRPush hZ hM(F,n+1,β) (show (StackOver.twoFibreProduct D.post D.node).toOver ⟶
          M(F,n+1,β).toOver from StackOver.twoFibreProductFst D.post D.node ≫ fg(F,n+1,β,stable))
        D.proper
        (qrrFlowGRRCharacterTotal hZ (stackFiniteLocallyFree_pullback D.nodeValue E) r
            (stackFiniteLocallyFree_pullback_rank D.nodeValue E r hr) l
          ((qrrFlowGRRCharacterTotal hZ (stackFiniteLocallyFree_pullback
              ((StackOver.twoFibreProductSnd D.post D.node).left ≫ D.left.left) D.lineLeft) 1
              (stackFiniteLocallyFree_pullback_rank
                ((StackOver.twoFibreProductSnd D.post D.node).left ≫ D.left.left) D.lineLeft 1
                D.isLineLeft.rank_one) 1 ^ a)
            ((qrrFlowGRRCharacterTotal hZ (stackFiniteLocallyFree_pullback
                ((StackOver.twoFibreProductSnd D.post D.node).left ≫ D.right.left) D.lineRight) 1
                (stackFiniteLocallyFree_pullback_rank
                  ((StackOver.twoFibreProductSnd D.post D.node).left ≫ D.right.left) D.lineRight 1
                  D.isLineRight.rank_one) 1 ^ c)
              (qrrFlowGRRGysin D.hU hM(A,n+2,d₁+d₂) hM(F,n+2,β) D.node D.post 2 D.regular
                (qrrFlowGRRPull hM(F,n+2,β) hM(F,n+1,β) fg(F,n+1,β,stable) flat 1 pure y))))) := by
  have h : (DirectSum.toModule ℚ ℤ CH[StackOver.twoFibreProduct D.post D.node] fun m =>
      (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (StackOver.twoFibreProduct D.post D.node).X d)
        ((m + ((1 : ℕ) : ℤ)) - ((2 : ℕ) : ℤ))).comp
        ((refinedGysin D.hU hM(A,n+2,d₁+d₂) hM(F,n+2,β) D.node D.post 2 D.regular
            (m + ((1 : ℕ) : ℤ))).comp
          (rationalChowFlatPullback hM(F,n+2,β) hM(F,n+1,β) fg(F,n+1,β,stable) flat 1 pure m))) =
      qrrFlowGRRGysin D.hU hM(A,n+2,d₁+d₂) hM(F,n+2,β) D.node D.post 2 D.regular ∘ₗ
        qrrFlowGRRPull hM(F,n+2,β) hM(F,n+1,β) fg(F,n+1,β,stable) flat 1 pure := by
    refine DirectSum.linearMap_ext ℚ fun m => LinearMap.ext fun γ => ?_
    simp only [LinearMap.comp_apply]
    rw [qrrFlowGRRPull_lof, qrrFlowGRRGysin_lof, DirectSum.toModule_lof]
    rfl
  rw [D.term_eq E r hr flat pure l a c, h]
  rfl

/-- The operator of a node datum along a family of curves applied to a class. -/
theorem QrrFlowGRRNodeDatum.termAlong_apply {C T : StackOver B₀}
    (hC : IsSeparatedDMFiniteType C) (hT : IsSeparatedDMFiniteType T)
    (φ : StackOver.Hom C M(F,n+2,β)) (q : StackOver.Hom C T)
    (flat : IsFlatMorphismDMStacks q.left)
    (pure : IsPureRelativeDimensionDMStacks q.left 1) (hq : IsProperMorphismDMStacks hC hT q)
    (l a c : ℕ) (g : StackOver.Hom C M(A,n+2,d₁+d₂))
    (hg : g = (show C.toOver ⟶ M(A,n+2,d₁+d₂).toOver from φ ≫ D.post))
    (hZ : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g D.node))
    (hf : IsProperMorphismDMStacks hZ hC (StackOver.twoFibreProductFst g D.node)) (y : CH[T]) :
    D.termAlong hC hT φ q flat pure hq E r hr l a c y =
      qrrFlowGRRPush hC hT q hq (qrrFlowGRRCharacterAlong hC φ E r hr l
        (qrrFlowGRRPush hZ hC (StackOver.twoFibreProductFst g D.node) hf
          ((qrrFlowGRRCharacterTotal hZ (stackFiniteLocallyFree_pullback
              ((StackOver.twoFibreProductSnd g D.node).left ≫ D.left.left) D.lineLeft) 1
              (stackFiniteLocallyFree_pullback_rank
                ((StackOver.twoFibreProductSnd g D.node).left ≫ D.left.left) D.lineLeft 1
                D.isLineLeft.rank_one) 1 ^ a)
            ((qrrFlowGRRCharacterTotal hZ (stackFiniteLocallyFree_pullback
                ((StackOver.twoFibreProductSnd g D.node).left ≫ D.right.left) D.lineRight) 1
                (stackFiniteLocallyFree_pullback_rank
                  ((StackOver.twoFibreProductSnd g D.node).left ≫ D.right.left) D.lineRight 1
                  D.isLineRight.rank_one) 1 ^ c)
              (qrrFlowGRRGysin D.hU hM(A,n+2,d₁+d₂) hC D.node g 2 D.regular
                (qrrFlowGRRPull hC hT q flat 1 pure y)))))) := by
  subst hg
  rfl

end HodgeAtoms
