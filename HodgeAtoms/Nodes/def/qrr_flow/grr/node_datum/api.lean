module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum
import all HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack

/-- On a homogeneous class, the total Chern character operator of a module of constant rank
acts by the graded Chern character operation in the shifted degree. -/
theorem qrrFlowGRRCharacterTotal_lof {Z : StackOver (Spec (CommRingCat.of ℂ))}
    (hZ : IsSeparatedDMFiniteType Z) (F : StackFiniteLocallyFreeModule Z.X) (r : ℕ)
    (hr : ∀ x t, (F.pullback x).rank t = r) (l : ℕ) (m : ℤ)
    (γ : rationalChowGroup Z.X m) :
    qrrFlowGRRCharacterTotal hZ F r hr l
        (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Z.X d) m γ) =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Z.X d) (m - (l : ℤ))
        ((dmStackChernCharacter Z hZ).1 F r hr l m γ) :=
  DirectSum.toModule_lof ℚ m γ

namespace QrrFlowGRRNodeDatum

variable {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over} {n : ℕ}
  {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over)}
  {stable : β ≠ 0 ∨ 3 ≤ n + 1} {I : Finset (Fin n)}
  {d₁ d₂ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint A.over)}

/-- The left cotangent line at the node has rank one. -/
theorem isLineLeft_rank (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂) :
    ∀ x t, (D.lineLeft.pullback x).rank t = 1 :=
  And.left D.isLineLeft

/-- The right cotangent line at the node has rank one. -/
theorem isLineRight_rank (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂) :
    ∀ x t, (D.lineRight.pullback x).rank t = 1 :=
  And.left D.isLineRight

/-- The contribution of the nodes of one splitting type is the proper pushforward after the
Chern character operators at the node after the refined Gysin map of the node composed with
the flat pullback along the stabilization. -/
theorem term_eq (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r)
    (flat : IsFlatMorphismDMStacks
      (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left)
    (pure : IsPureRelativeDimensionDMStacks
      (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1.left 1)
    (l a c : ℕ) :
    D.term E r hr flat pure l a c =
      (DirectSum.toModule ℚ ℤ _ fun m =>
        (DirectSum.lof ℚ ℤ _ m).comp
          (chowProperPushforward ℂ m
            (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
              (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
            (stableMapDMRealization_dm F (n + 1) β) _ D.proper)) ∘ₗ
      (qrrFlowGRRCharacterTotal
          (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
            (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
          (stackFiniteLocallyFree_pullback D.nodeValue E) r
          (stackFiniteLocallyFree_pullback_rank D.nodeValue E r hr) l *
        (qrrFlowGRRCharacterTotal
            (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
              (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
            (stackFiniteLocallyFree_pullback
              ((StackOver.twoFibreProductSnd D.post D.node).left ≫ D.left.left) D.lineLeft)
            1 (stackFiniteLocallyFree_pullback_rank
              ((StackOver.twoFibreProductSnd D.post D.node).left ≫ D.left.left) D.lineLeft 1
              D.isLineLeft_rank) 1 ^ a *
          qrrFlowGRRCharacterTotal
            (twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
              (stableMapDMRealization_dm F (n + 2) β) D.node D.post)
            (stackFiniteLocallyFree_pullback
              ((StackOver.twoFibreProductSnd D.post D.node).left ≫ D.right.left) D.lineRight)
            1 (stackFiniteLocallyFree_pullback_rank
              ((StackOver.twoFibreProductSnd D.post D.node).left ≫ D.right.left) D.lineRight 1
              D.isLineRight_rank) 1 ^ c)) ∘ₗ
      (DirectSum.toModule ℚ ℤ _ fun m =>
        (DirectSum.lof ℚ ℤ _ _).comp
          ((refinedGysin D.hU (stableMapDMRealization_dm A (n + 2) (d₁ + d₂))
              (stableMapDMRealization_dm F (n + 2) β) D.node D.post 2 D.regular _).comp
            (rationalChowFlatPullback (stableMapDMRealization_dm F (n + 2) β)
              (stableMapDMRealization_dm F (n + 1) β)
              (actualStabilizationStableRange F (n + 1) β stable).2.val.2.1 flat 1 pure m))) := by
  rfl

end QrrFlowGRRNodeDatum

end HodgeAtoms
