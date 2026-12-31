module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marking_cycle
import all HodgeAtoms.Nodes.«def».qrr_flow.grr.marking_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section_exists

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack QRR
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)

variable (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    {W : Finset ℤ} (hW : 0 ∉ W) (B : W → FiniteLocallyFreeSheaf F.scheme) (u s : ℕ)

/-- First-mark forgetting admits all the original marked sections,
and the morphisms used in the corrected cycle are proper. -/
theorem qrrFlowGRRSections (stable : β ≠ 0 ∨ 3 ≤ n) :
    let hN := stableMapDMRealization_dm F n β
    let hM := stableMapDMRealization_dm F (n+1) β
    let g := (actualStabilizationStableRange F n β stable).2.val.2.1
    ∃ σ : ∀ i : Fin n, ForgettingMarkedSection F n β stable i,
      IsFlatMorphismDMStacks g.left ∧ IsPureRelativeDimensionDMStacks g.left 1 ∧
      (∀ i, IsProperMorphismDMStacks hN hM (σ i).hom) ∧ IsProperMorphismDMStacks hM hN g := by
  intro hN hM g
  have h : ∀ i : Fin n, Nonempty (ForgettingMarkedSection F n β stable i) := by
    intro i
    obtain ⟨σ, p, e, hp⟩ := forgettingMarkedSection_exists F n β stable i
    exact ⟨⟨p, σ, e, hp⟩⟩
  obtain ⟨_, _, flat, pure, hp, _⟩ := unitForgetting F n β stable
  exact ⟨fun i => (h i).some, flat, pure, fun i => properDMStack_hom_isProper hN hM
    (stableMapDMRealization_properties.{0} F n β).2.2.2.2.2 _, hp⟩

/-- Pairing the Chow expansion at one homology degree computes the full
marking correction and leaves only the ordered boundary test. -/
theorem qrrFlowGRRChowPairing (stable : β ≠ 0 ∨ 3 ≤ n)
    (σ : ∀ i : Fin n, ForgettingMarkedSection F n β stable i)
    (V : FiniteLocallyFreeSheaf F.scheme)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r) (hV : ∀ x, V.rank x = r)
    (e : (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ (normalChartEtaleModule F.scheme).obj V.obj)
    (a : Fin n → CohomologyRing F) (b : Fin n → ℕ) (t : ℕ) :
    let N := stableMapDMRealization F n β
    let hN := stableMapDMRealization_dm F n β
    let M := stableMapDMRealization F (n+1) β
    let hM := stableMapDMRealization_dm F (n+1) β
    let g := (actualStabilizationStableRange F n β stable).2.val.2.1
    ∀ (flat : IsFlatMorphismDMStacks g.left) (pure : IsPureRelativeDimensionDMStacks g.left 1)
      (hs : ∀ i, IsProperMorphismDMStacks hN hM (σ i).hom)
      (hp : IsProperMorphismDMStacks hM hN g),
    let P := ((List.finRange n).map fun i => stableMapPsiPowerTotal F n β i (b i)).prod
    let x := (virtualFundamentalClass F n β).classes
    let A := ((qrrFlowTwistingOperationTotal n β W hW B s).coeff u).val
    let D := TopologicalSpace.dim F.over.left
    ∀ (y : CH[N]) (Z : ℕ → ℕ → CH[N]),
      P y = (∑ z : Fin (t+2),
        let j := z.val
        let l := t + 1 - j
        if l ≤ D then (bernoulli j / (j.factorial : ℚ)) •
          (qrrFlowGRRMarkingCycle F n β stable σ E r hr b j l flat pure hs hp + P (Z j l))
        else 0) →
      qrrFlowVirtualPairing F n β b a (s+t) A y =
        ∑ z : Fin (t+2),
          let j := z.val
          let l := t + 1 - j
          if l ≤ D then ((bernoulli j : ℂ) / (j.factorial : ℂ)) *
            (qrrFlowVirtualPairing F (n+1) β (Fin.cons (α := fun _ => ℕ) j b)
              (Fin.cons (α := fun _ => CohomologyRing F) (bundleChernCharacter F V l) a) s
              ((qrrFlowTwistingOperationTotal (n+1) β W hW B s).coeff u).val
              (virtualFundamentalClass F (n+1) β).classes -
              (∑ i, if 1 ≤ b i + j then
                qrrFlowVirtualPairing F n β (Function.update b i (b i + j - 1))
                  (Function.update a i (bundleChernCharacter F V l * a i)) s A x
                else 0) + qrrFlowVirtualPairing F n β b a (s+t) A (Z j l))
          else 0 := by
  intro N hN M hM g flat pure hs hp P x A D y Z h
  let test := (qrrFlowEvaluationPairing F n β a
    (gwVirtualDimension F n β - ∑ i, (b i : ℤ) - ((s+t : ℕ) : ℤ))).comp A
  let C := fun j l => qrrFlowGRRMarkingCycle F n β stable σ E r hr b j l flat pure hs hp
  rw [qrrFlowVirtualPairing_eval F n β b a (s+t) A y]
  refine (qrrFlowGRRChowTest test t D (P y) C (fun j l => P (Z j l)) h).trans ?_
  refine Finset.sum_congr rfl fun z _ => ?_
  dsimp only
  split
  · rw [qrrFlowVirtualPairing_eval F n β b a (s+t) A (Z _ _)]
    refine congrArg (((bernoulli z.val : ℂ) / (z.val.factorial : ℂ)) * ·) (congrArg (· + test (P (Z z.val (t + 1 - z.val)))) ?_)
    exact qrrFlowGRRMarkingFormula F n β hW B u s stable σ V (t + 1 - z.val) E r hr hV e a b z.val t
      (by omega) flat pure hs hp
  · rfl

end HodgeAtoms
