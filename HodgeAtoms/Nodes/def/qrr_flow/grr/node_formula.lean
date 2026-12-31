module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marking_cycle
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.branch_sum
import HodgeAtoms.Nodes.«def».qrr_flow.grr.total_operators.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.dualizing_formula
import HodgeAtoms.Nodes.«def».qrr_flow.grr.dualizing_powers
import HodgeAtoms.Nodes.«def».qrr_flow.grr.character_dimension.over_base
import HodgeAtoms.Nodes.«def».qrr_flow.grr.character_dimension
import HodgeAtoms.Nodes.«def».qrr_flow.grr.section_character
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

/-- Riemann--Roch on the universal curve over the stable maps to `F`: the Chern character of the
index of a bundle is the Bernoulli sum of the cycles of the extra marking, corrected by the
sections, and of the contributions of the nodes, one for each splitting type in the ambient
projective space. -/
theorem qrrFlowGRRNodalFormula (F A : SmoothProjectiveComplexVariety) (m : ℕ)
    (hA : Nonempty (A.over ≅
      Over.mk (ProjectiveSpace.toBase (Fin (m+1)) (Spec (CommRingCat.of ℂ)))))
    (j : F.over ⟶ A.over) [IsClosedImmersion j.left] (n : ℕ) (β : H₂(F))
    (stable : β ≠ 0 ∨ 3 ≤ n + 1)
    (σ : ∀ i : Fin (n+1), ForgettingMarkedSection F (n+1) β stable i)
    (V : FiniteLocallyFreeSheaf F.scheme)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r) (hV : ∀ x, V.rank x = r)
    (e : (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ (normalChartEtaleModule F.scheme).obj V.obj)
    (t : ℕ) (ht : 0 < t)
    (S : Finset (H₂(A) × H₂(A)))
    (hS : ∀ x, x ∈ S ↔ x.1 + x.2 = pf(j,β) ∧
      (∃ c, x.1 ∈ representedStableMapHomologyClasses A.over c) ∧
      (∃ c, x.2 ∈ representedStableMapHomologyClasses A.over c))
    (D : ∀ (I : Finset (Fin n)) (x : H₂(A) × H₂(A)), x.1 + x.2 = pf(j,β) →
      (x.1 ≠ 0 ∨ 3 ≤ I.card + 1) → (x.2 ≠ 0 ∨ 3 ≤ Iᶜ.card + 2) →
        QrrFlowGRRNodeDatum F A j n β stable I x.1 x.2)
    (flat : IsFlatMorphismDMStacks (actualStabilizationStableRange F (n+1) β stable).2.val.2.1.left)
    (pure : IsPureRelativeDimensionDMStacks
      (actualStabilizationStableRange F (n+1) β stable).2.val.2.1.left 1)
    (hs : ∀ i, IsProperMorphismDMStacks (stableMapDMRealization_dm F (n+1) β)
      (stableMapDMRealization_dm F (n+2) β) (σ i).hom)
    (hp : IsProperMorphismDMStacks (stableMapDMRealization_dm F (n+2) β)
      (stableMapDMRealization_dm F (n+1) β)
      (actualStabilizationStableRange F (n+1) β stable).2.val.2.1)
    (b : Fin (n+1) → ℕ) :
    let x := ((List.finRange (n+1)).map fun i => stableMapPsiPowerTotal F (n+1) β i (b i)).prod
      (virtualFundamentalClass F (n+1) β).classes
    stableMapIndexChernCharacterTotal (n+1) β ((normalChartEtaleModule F.scheme).obj V.obj)
        (SchemeEtaleZariski.zariskiEtaleModule_isFiniteLocallyFree F.scheme V) t x =
      ∑ z : Fin (t+2),
        let k := z.val
        let l := t + 1 - k
        if l ≤ TopologicalSpace.dim F.over.left then
          (bernoulli k / (k.factorial : ℚ)) •
            (qrrFlowGRRMarkingCycle F (n+1) β stable σ E r hr b k l flat pure hs hp +
              ∑ m ∈ Finset.range (k-1), (-1 : ℤ)^m • ∑ I : Finset (Fin n), ∑ d ∈ S,
                if h : d.1 + d.2 = pf(j,β) ∧ (d.1 ≠ 0 ∨ 3 ≤ I.card + 1) ∧
                    (d.2 ≠ 0 ∨ 3 ≤ Iᶜ.card + 2)
                then (D I d h.1 h.2.1 h.2.2).term E r hr flat pure l m (k-2-m) x else 0)
        else 0 := by
  intro x
  obtain ⟨Λ⟩ := qrrFlowGRRDualizingLine_exists F (n+1) β stable σ
  refine (qrrFlowGRRDualizingFormula F A m hA j n β stable σ V E r hr hV e Λ t S hS D flat pure
    hp x).trans ?_
  refine Finset.sum_congr rfl fun z _ => ?_
  dsimp only
  split
  · rename_i hl
    rw [qrrFlowGRRMarkingCycle_eq, qrrFlowGRRDualizingLine_power Λ flat pure hs]
  · rename_i hl
    have hl' : TopologicalSpace.dim F.over.left < t + 1 - z.val := not_le.mp hl
    have h₁ : qrrFlowGRRExtraCharacter F (n+1) β E r hr (t + 1 - z.val) = 0 := by
      rw [qrrFlowGRRExtraCharacter_eq]
      refine qrrFlowGRRCharacterTotal_eq_zero F _ ((evaluationProductMorphism F (n+2) β).left ≫
        schemeStackMap (WidePullback.π (fun _ : Fin (n+2) => F.over.hom) 0))
        (qrrFlowGRREvaluation_over F (n+2) β 0) E _ r _ ?_ _ hl'
      · exact qrrFlowGRRBundleComp (stableMapDMRealization_dm F (n+2) β).1
          (schemeStack_isDeligneMumford _) (schemeStack_isDeligneMumford _) _ _ _ rfl E
    rw [h₁, LinearMap.zero_apply, map_zero, zero_add, Finset.sum_eq_zero, smul_zero]
    intro m' _
    rw [Finset.sum_eq_zero, smul_zero]
    intro I _
    refine Finset.sum_eq_zero fun d _ => ?_
    split
    · rw [QrrFlowGRRNodeDatum.term_eq_zero _ E r hr flat pure _ _ _
        (qrrFlowGRRCharacterTotal_eq_zero F _ _ (QrrFlowGRRNodeDatum.nodeValue_over _) E _ r _
          ⟨Iso.refl _⟩ _ hl'),
        LinearMap.zero_apply]
    · rfl

end HodgeAtoms
