module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut

import all HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut
import HodgeAtoms.Nodes.«def».qrr_flow.grr.restrict_gysin
import HodgeAtoms.Nodes.«def».qrr_flow.grr.match_initial_aux
import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators.lof.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_degree
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_iter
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

/-- In the stable ambient range, the Cartesian square of universal curves identifies the nodal pullback with the splitting class in the direct sum over all degrees. -/
theorem qrrFixedTotal {F A : SmoothProjectiveComplexVariety}
    {j : F.over ⟶ A.over} [AlgebraicGeometry.IsClosedImmersion j.left] {n : ℕ} {β : H₂(F)}
    {stable : β ≠ 0 ∨ 3 ≤ n + 1} {I : Finset (Fin n)} {d₁ d₂ : H₂(A)}
    {D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂}
    {m : ℕ} (hA : Nonempty (A.over ≅ Over.mk (ProjectiveSpace.toBase (Fin (m+1)) B₀)))
    (s : d₁+d₂ ≠ 0 ∨ 3 ≤ n+1)
    (b : StackOver.Hom M(F,n+1,β) M(A,n+1,d₁+d₂))
    (sq : IsTwoCartesian D.post.left (actualStabilizationStableRange F (n+1) β stable).2.val.2.1.left
      (actualStabilizationStableRange A (n+1) (d₁+d₂) s).2.val.2.1.left b.left)
    (flat : IsFlatMorphismDMStacks (actualStabilizationStableRange F (n+1) β stable).2.val.2.1.left)
    (pure : IsPureRelativeDimensionDMStacks
      (actualStabilizationStableRange F (n+1) β stable).2.val.2.1.left 1)
    {x₁ x₂ : H₂(F)} (hx : x₁ + x₂ = β) (K : QrrFlowGRRNodeCut D x₁ x₂) :
    qrrFlowGRRPull K.cut.stack_dm D.nodes_dm K.toNodes K.flat 0 K.pure
        (D.nodeClass flat pure (virtualFundamentalClass F (n+1) β).classes) =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup K.cut.stack.X d) _ K.cut.splitClass := by
  obtain ⟨d,hd,he⟩ := qrrFixedGysin hA s b sq hx K flat pure
  have hn : (I.card+1) + (Iᶜ.card+2) = (n+1)+2 := by
    have hc := Finset.card_add_card_compl I
    rw [Fintype.card_fin] at hc
    omega
  have hdim := OneNodeCut.dim_add_one F β x₁ hn
  rw [show β - x₁ = x₂ by rw [← hx, add_sub_cancel_left]] at hdim
  have h : descendantCycleDim F (n+1) (fun _ => 0) β = d := by omega
  rw [matchInitialVirtualLoF F (n+1) β,h,he,lof_rationalChowReindex]
  simp only [QrrFlowGRRNodeDatum.nodeClass, DirectSum.toModule_lof, LinearMap.comp_apply,
    qrrFlowGRRPull_lof]

end HodgeAtoms
