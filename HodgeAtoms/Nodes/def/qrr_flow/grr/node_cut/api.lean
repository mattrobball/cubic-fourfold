module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum.cotangent_rank.api
import all HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut
import all HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum
import all HodgeAtoms.Nodes.«def».qrr_flow.grr.total_operators

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms.QrrFlowGRRNodeDatum

open Stack QRR

set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "hM(" Y "," n "," β ")" => stableMapDMRealization_dm Y n β

variable {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over} {n : ℕ} {β : H₂(F)}
  {stable : β ≠ 0 ∨ 3 ≤ n + 1} {I : Finset (Fin n)} {d₁ d₂ : H₂(A)}

/-- The cotangent line of the left branch has rank one. -/
theorem lineAtLeft_rank (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂) :
    ∀ x t, (D.lineAtLeft.pullback x).rank t = 1 :=
  stackFiniteLocallyFree_pullback_rank _ D.lineLeft 1 D.isLineLeft.rank_one

/-- The cotangent line of the right branch has rank one. -/
theorem lineAtRight_rank (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂) :
    ∀ x t, (D.lineAtRight.pullback x).rank t = 1 :=
  stackFiniteLocallyFree_pullback_rank _ D.lineRight 1 D.isLineRight.rank_one

/-- The contribution of the nodes: the class on the nodes, the characters there, and pushforward. -/
theorem term_parts (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r)
    (flat : IsFlatMorphismDMStacks (actualStabilizationStableRange F (n+1) β stable).2.val.2.1.left)
    (pure : IsPureRelativeDimensionDMStacks
      (actualStabilizationStableRange F (n+1) β stable).2.val.2.1.left 1) (l a c : ℕ) :
    D.term E r hr flat pure l a c =
      qrrFlowGRRPush D.nodes_dm hM(F,n+1,β) D.toMaps D.proper ∘ₗ
        qrrFlowGRRNodeCharacter D.nodes_dm (stackFiniteLocallyFree_pullback D.nodeValue E)
          D.lineAtLeft D.lineAtRight r (stackFiniteLocallyFree_pullback_rank D.nodeValue E r hr)
          D.lineAtLeft_rank D.lineAtRight_rank l a c ∘ₗ D.nodeClass flat pure := by
  rfl

end HodgeAtoms.QrrFlowGRRNodeDatum
