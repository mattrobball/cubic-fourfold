module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut.character.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cuts_exist
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut_class
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut_boundary

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)

local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false in
local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β

/-- On the virtual class, the contribution of the nodes of one ambient splitting type is the sum
of the matched cycles over the splittings of the class of the stable maps to `F` above it. -/
theorem qrrFlowGRRNodeTerm_virtual (F A : SmoothProjectiveComplexVariety) (m : ℕ)
    (hA : Nonempty (A.over ≅
      Over.mk (ProjectiveSpace.toBase (Fin (m+1)) (Spec (CommRingCat.of ℂ)))))
    (j : F.over ⟶ A.over) [IsClosedImmersion j.left] (n : ℕ) (β : H₂(F))
    (stable : β ≠ 0 ∨ 3 ≤ n + 1) (I : Finset (Fin n))
    (d₁ d₂ : H₂(A)) (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r)
    (flat : IsFlatMorphismDMStacks (actualStabilizationStableRange F (n+1) β stable).2.val.2.1.left)
    (pure : IsPureRelativeDimensionDMStacks
      (actualStabilizationStableRange F (n+1) β stable).2.val.2.1.left 1)
    (S : Finset (H₂(F) × H₂(F)))
    (hS : ∀ x, x ∈ S ↔ x.1 + x.2 = β ∧ pf(j,x.1) = d₁ ∧ pf(j,x.2) = d₂ ∧
      (x.1 ≠ 0 ∨ 3 ≤ I.card + 1) ∧ (x.2 ≠ 0 ∨ 3 ≤ Iᶜ.card + 2) ∧
      (∃ c, x.1 ∈ representedStableMapHomologyClasses F.over c) ∧
      (∃ c, x.2 ∈ representedStableMapHomologyClasses F.over c)) :
    ∃ y : H₂(F) × H₂(F) → ℕ → ℕ → ℕ → CH[M(F,n+1,β)],
      (∀ x ∈ S, ∀ l a c, qrrFlowGRRBoundaryCycle F β x.1 x.2 I E r hr l a c (y x l a c)) ∧
      ∀ l a c, D.term E r hr flat pure l a c (virtualFundamentalClass F (n+1) β).classes =
        ∑ x ∈ S, y x l a c := by
  obtain ⟨K, hK⟩ := qrrFlowGRRNodeCuts_exist F A j n β stable I d₁ d₂ D S hS
  let V := (virtualFundamentalClass F (n+1) β).classes
  let ops (l a c : ℕ) := qrrFlowGRRNodeCharacter D.nodes_dm (stackFiniteLocallyFree_pullback D.nodeValue E)
    D.lineAtLeft D.lineAtRight r (stackFiniteLocallyFree_pullback_rank D.nodeValue E r hr)
    D.lineAtLeft_rank D.lineAtRight_rank l a c
  let y (x : S) (l a c : ℕ) : CH[M(F,n+1,β)] :=
    qrrFlowGRRPush D.nodes_dm (stableMapDMRealization_dm F (n+1) β) D.toMaps D.proper
      (qrrFlowGRRPush (K x).cut.stack_dm D.nodes_dm (K x).toNodes (K x).proper
        (qrrFlowGRRPull (K x).cut.stack_dm D.nodes_dm (K x).toNodes (K x).flat 0 (K x).pure
          (ops l a c (D.nodeClass flat pure V))))
  refine ⟨fun x l a c => if h : x ∈ S then y ⟨x, h⟩ l a c else 0, fun x hx l a c => ?_, fun l a c => ?_⟩
  · have hβ := ((hS x).1 hx).1
    simp only [hx, dite_true]
    have key := qrrFlowGRRNodeCut_boundary E r hr hβ (K ⟨x, hx⟩) l a c
      (stackFiniteLocallyFree_pullback_rank _ _ r (stackFiniteLocallyFree_pullback_rank D.nodeValue E r hr))
      (stackFiniteLocallyFree_pullback_rank _ _ 1 D.lineAtLeft_rank)
      (stackFiniteLocallyFree_pullback_rank _ _ 1 D.lineAtRight_rank)
    rw [← qrrFlowGRRNodeCut_class hA flat pure hβ (K ⟨x, hx⟩),
      ← qrrFlowGRRNodeCharacter_pull] at key
    exact key
  · rw [D.term_parts, LinearMap.comp_apply, LinearMap.comp_apply]
    rw [hK (ops l a c (D.nodeClass flat pure V)), map_sum, ← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun x _ => by simp only [x.2, dite_true]; rfl

end HodgeAtoms
