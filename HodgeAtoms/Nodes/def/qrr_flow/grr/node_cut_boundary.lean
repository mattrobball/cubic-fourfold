module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut

import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut.decoration.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut.comparison.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_line
import HodgeAtoms.Nodes.«def».qrr_flow.grr.match_transport.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators.lof.api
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

/-- On the stable maps cut at a node, the characters at the node applied to the product of the two
virtual classes and pushed forward to the stable maps to `F` give the boundary cycle. -/
theorem qrrFlowGRRNodeCut_boundary {F A : SmoothProjectiveComplexVariety}
    {j : F.over ⟶ A.over} [IsClosedImmersion j.left] {n : ℕ} {β : H₂(F)}
    {stable : β ≠ 0 ∨ 3 ≤ n + 1} {I : Finset (Fin n)} {d₁ d₂ : H₂(A)}
    {D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂}
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r)
    {x₁ x₂ : H₂(F)} (hx : x₁ + x₂ = β) (K : QrrFlowGRRNodeCut D x₁ x₂) (l a c : ℕ)
    (hE : ∀ x t, ((stackFiniteLocallyFree_pullback K.toNodes.left
      (stackFiniteLocallyFree_pullback D.nodeValue E)).pullback x).rank t = r)
    (h₁ : ∀ x t, ((stackFiniteLocallyFree_pullback K.toNodes.left D.lineAtLeft).pullback x).rank t = 1)
    (h₂ : ∀ x t, ((stackFiniteLocallyFree_pullback K.toNodes.left D.lineAtRight).pullback x).rank t = 1) :
    qrrFlowGRRBoundaryCycle F β x₁ x₂ I E r hr l a c
      (qrrFlowGRRPush D.nodes_dm hM(F,n+1,β) D.toMaps D.proper
        (qrrFlowGRRPush K.cut.stack_dm D.nodes_dm K.toNodes K.proper
          (qrrFlowGRRNodeCharacter K.cut.stack_dm
            (stackFiniteLocallyFree_pullback K.toNodes.left (stackFiniteLocallyFree_pullback D.nodeValue E))
            (stackFiniteLocallyFree_pullback K.toNodes.left D.lineAtLeft)
            (stackFiniteLocallyFree_pullback K.toNodes.left D.lineAtRight) r hE h₁ h₂ l a c
            (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup K.cut.stack.X d) _ K.cut.splitClass)))) := by
  obtain ⟨P,hP⟩ := qrrFlowGRRCotangentExists F (I.card+1) x₁ (Fin.last I.card)
  obtain ⟨R,hR⟩ := qrrFlowGRRCotangentExists F (Iᶜ.card+2) x₂ 0
  let v := schemeStackMap (WidePullback.π (fun _ : Fin (Iᶜ.card+2) => F.over.hom) 0)
  let y := (evaluationProductMorphism F (Iᶜ.card+2) x₂).left
  let B := stackFiniteLocallyFree_pullback y (stackFiniteLocallyFree_pullback v E)
  have hB := stackFiniteLocallyFree_pullback_rank y _ r
    (stackFiniteLocallyFree_pullback_rank v E r hr)
  have hdec := qrrCutApply K.cut P hP R hR B r hB l a c
  have hch := qrrCutNodeCharacter E r hr K l a c hE h₁ h₂ P hP R hR
  rw [qrrFlowGRRBoundaryCycle_eq]
  refine ⟨K.cut.left_dm, K.cut.right_dm, K.cut.target_dm, K.cut.P, K.cut.product_dm,
    K.cut.x, K.cut.y, K.cut.product, K.cut.values_dm, K.cut.matching_dm,
    K.cut.test, K.cut.ι, K.cut.regular, K.cut.inclusion, K.cut.test_proper,
    ⟨K.cut.value_left⟩, ⟨K.cut.value_right⟩, K.cut.p, K.cut.proper, K.marks,
    K.marks_left, K.marks_right, ⟨K.cut.glue⟩, ?_⟩
  rw [qrrCutPush K.cut.stack_dm D.nodes_dm K.cut.target_dm K.toNodes D.toMaps K.cut.p
    K.proper D.proper K.cut.proper K.glued, hch, hdec, qrrFlowGRRPush_lof]
  rfl

end HodgeAtoms
