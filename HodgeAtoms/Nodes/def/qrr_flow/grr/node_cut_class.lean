module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut

import HodgeAtoms.Nodes.«def».qrr_flow.grr.postcomp_cartesian
import HodgeAtoms.Nodes.«def».qrr_flow.grr.fixed_total.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_range
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty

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

/-- On the stable maps cut at a node, the class of the nodes given by the virtual class of the stable
maps to `F` is the refined Gysin pullback of the product of the two virtual classes. -/
theorem qrrFlowGRRNodeCut_class {F A : SmoothProjectiveComplexVariety} {m : ℕ}
    (hA : Nonempty (A.over ≅
      Over.mk (ProjectiveSpace.toBase (Fin (m+1)) (Spec (CommRingCat.of ℂ)))))
    {j : F.over ⟶ A.over} [IsClosedImmersion j.left] {n : ℕ} {β : H₂(F)}
    {stable : β ≠ 0 ∨ 3 ≤ n + 1} {I : Finset (Fin n)} {d₁ d₂ : H₂(A)}
    {D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂}
    (flat : IsFlatMorphismDMStacks (actualStabilizationStableRange F (n+1) β stable).2.val.2.1.left)
    (pure : IsPureRelativeDimensionDMStacks
      (actualStabilizationStableRange F (n+1) β stable).2.val.2.1.left 1)
    {x₁ x₂ : H₂(F)} (hx : x₁ + x₂ = β) (K : QrrFlowGRRNodeCut D x₁ x₂) :
    qrrFlowGRRPull K.cut.stack_dm D.nodes_dm K.toNodes K.flat 0 K.pure
        (D.nodeClass flat pure (virtualFundamentalClass F (n+1) β).classes) =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup K.cut.stack.X d) _ K.cut.splitClass := by
  rcases isEmpty_or_nonempty (StackPoints K.cut.stack.X) with h | hz
  · apply DirectSum.ext_component ℚ
    intro i
    have := rationalChowGroup_subsingleton_of_isEmpty K.cut.stack.X i
    exact Subsingleton.elim _ _
  obtain ⟨he,s⟩ := qrrCutRange K hz.some
  obtain ⟨p,hp⟩ : ∃ p : StackOver.Hom M(F,n+1,β) M(A,n+1,d₁+d₂), QrrFlowGRRPostcomp j p := by
    rw [← he]
    exact qrrFlowGRRPostcomp_exists F A j (n+1) β
  exact qrrFixedTotal hA s p (qrrPostcompCartesian stable s hp D.isPost) flat pure hx K

end HodgeAtoms
