module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.dualizing_line
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.branch_sum
import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.expansion
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_exists
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_pull
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_formula
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve_nonempty
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_nonempty

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "hM(" Y "," n "," β ")" => stableMapDMRealization_dm Y n β
set_option quotPrecheck false in
local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β
set_option quotPrecheck false in
local notation "fg(" F "," n "," β "," s ")" =>
  (actualStabilizationStableRange F n β s).2.val.2.1

/-- Riemann--Roch on the universal curve over the stable maps to `F`, on every Chow class: the
Chern character of the index of a bundle is the Bernoulli sum of the pushed powers of the dualizing
class and of the contributions of the nodes, one for each splitting type in the ambient projective
space. -/
theorem qrrFlowGRRDualizingFormula (F A : SmoothProjectiveComplexVariety) (m : ℕ)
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
    (Λ : QrrFlowGRRDualizingLine F (n+1) β stable σ) (t : ℕ)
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
    (hp : IsProperMorphismDMStacks (stableMapDMRealization_dm F (n+2) β)
      (stableMapDMRealization_dm F (n+1) β)
      (actualStabilizationStableRange F (n+1) β stable).2.val.2.1)
    (y : CH[M(F,n+1,β)]) :
    stableMapIndexChernCharacterTotal (n+1) β ((normalChartEtaleModule F.scheme).obj V.obj)
        (SchemeEtaleZariski.zariskiEtaleModule_isFiniteLocallyFree F.scheme V) t y =
      ∑ z : Fin (t+2),
        let k := z.val
        let l := t + 1 - k
        (bernoulli k / (k.factorial : ℚ)) •
          (qrrFlowGRRPush hM(F,n+2,β) hM(F,n+1,β) fg(F,n+1,β,stable) hp
              (qrrFlowGRRExtraCharacter F (n+1) β E r hr l ((Λ.operator ^ k)
                (qrrFlowGRRPull hM(F,n+2,β) hM(F,n+1,β) fg(F,n+1,β,stable) flat 1 pure y))) +
            ∑ m ∈ Finset.range (k-1), (-1 : ℤ)^m • ∑ I : Finset (Fin n), ∑ d ∈ S,
              if h : d.1 + d.2 = pf(j,β) ∧ (d.1 ≠ 0 ∨ 3 ≤ I.card + 1) ∧
                  (d.2 ≠ 0 ∨ 3 ≤ Iᶜ.card + 2)
              then (D I d h.1 h.2.1 h.2.2).term E r hr flat pure l m (k-2-m) y else 0) := by
  obtain ⟨c⟩ := qrrFlowGRRCover_exists F A m hA j n β stable
  obtain ⟨U⟩ := stableMapUniversalCurve_nonempty F (n+1) β
  have hV' := SchemeEtaleZariski.zariskiEtaleModule_isFiniteLocallyFree F.scheme V
  obtain ⟨R⟩ := stableMapIndexResolution_nonempty U hM(F,n+1,β).1 _ hV'
  apply c.injective
  refine (qrrFlowGRRPull_index c.hbase c.chart c.dim c.flat c.pure hV' R t y).trans ?_
  refine (qrrFlowGRRCoverFormula F A m hA j n β stable σ V E r hr hV e Λ t c R S hS D _).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  refine (qrrFlowGRRMapExpansion _ _ _ _ ?_ _ S _ _ ?_).symm
  · rw [Λ.operator_eq]
    exact qrrFlowGRRPull_main stable c.hcurve c.hbase c.map c.stackProj c.chart c.square c.flatProj
      c.pureProj c.properProj flat pure hp c.dim c.flat c.pure E r hr _ _ _ _ _
  · intro m' I x
    split
    · exact qrrFlowGRRPull_node _ c.hcurve c.hbase c.map c.stackProj c.chart c.square c.flatProj
        c.pureProj c.properProj flat pure c.dim c.flat c.pure E r hr _ _ _ _
    · exact map_zero _

end HodgeAtoms
