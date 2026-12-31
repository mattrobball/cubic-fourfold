module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.first_mark
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marked_test
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.section_character

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack QRR
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)

/-- Evaluate a linear difference with a finite family of supported corrections. -/
theorem qrrFlowGRRTestDifference {X : Type*} [AddCommGroup X] [Module ℚ X]
    {n : ℕ} (f : X →ₗ[ℚ] ℂ) (x y : X) (p : Fin n → Prop) [DecidablePred p]
    (z : Fin n → X) (a : ℂ) (c : Fin n → ℂ)
    (h : x = y - ∑ i, if p i then z i else 0) (hy : f y = a)
    (hz : ∀ i, p i → f (z i) = c i) :
    f x = a - ∑ i, if p i then c i else 0 := by
  rw [h, map_sub, map_sum, hy]
  refine congrArg (a - ·) (Finset.sum_congr rfl fun i _ => ?_)
  split
  · exact hz i ‹_›
  · exact map_zero f

variable (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    {W : Finset ℤ} (hW : 0 ∉ W) (B : W → FiniteLocallyFreeSheaf F.scheme) (u s : ℕ)

/-- First-mark forgetting and the full marking correction, tested against
any residual twist in the dimension prescribed by the GRR index term. -/
theorem qrrFlowGRRMarkingFormula (stable : β ≠ 0 ∨ 3 ≤ n)
    (σ : ∀ i : Fin n, ForgettingMarkedSection F n β stable i)
    (V : FiniteLocallyFreeSheaf F.scheme) (l : ℕ)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r) (hV : ∀ x, V.rank x = r)
    (e : (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ (normalChartEtaleModule F.scheme).obj V.obj)
    (a : Fin n → CohomologyRing F) (b : Fin n → ℕ) (j t : ℕ) (ht : j + l = t + 1) :
    let N := stableMapDMRealization F n β
    let hN := stableMapDMRealization_dm F n β
    let M := stableMapDMRealization F (n+1) β
    let hM := stableMapDMRealization_dm F (n+1) β
    let g := (actualStabilizationStableRange F n β stable).2.val.2.1
    ∀ (flat : IsFlatMorphismDMStacks g.left) (pure : IsPureRelativeDimensionDMStacks g.left 1)
      (hs : ∀ i, IsProperMorphismDMStacks hN hM (σ i).hom)
      (hp : IsProperMorphismDMStacks hM hN g),
    let push : CH[M] →ₗ[ℚ] CH[N] := DirectSum.toModule ℚ ℤ _ fun m =>
      (DirectSum.lof ℚ ℤ _ m).comp (chowProperPushforward ℂ m hM hN g hp)
    let p := schemeStackMap (Limits.WidePullback.π (fun _ : Fin (n+1) => F.over.hom) 0)
    let ev := evaluationProductMorphism F (n+1) β
    let G := stackFiniteLocallyFree_pullback p E
    let hg := stackFiniteLocallyFree_pullback_rank p E r hr
    let T : Module.End ℚ CH[M] := DirectSum.toModule ℚ ℤ _ fun m =>
      (DirectSum.lof ℚ ℤ _ (m - (l : ℤ))).comp ((dmStackChernCharacter M hM).1
        (stackFiniteLocallyFree_pullback ev.left G) r
        (stackFiniteLocallyFree_pullback_rank ev.left G r hg) l m)
    let Q : CH[N] →ₗ[ℚ] CH[M] := DirectSum.toModule ℚ ℤ _ fun m =>
      (DirectSum.lof ℚ ℤ _ (m + ((1 : ℕ) : ℤ))).comp (rationalChowFlatPullback hM hN g flat 1 pure m)
    let S (i : Fin n) : CH[N] →ₗ[ℚ] CH[M] := DirectSum.toModule ℚ ℤ _ fun m =>
      (DirectSum.lof ℚ ℤ _ m).comp (chowProperPushforward ℂ m hN hM (σ i).hom (hs i))
    let U := push.comp T
    let P := fun c : Fin n → ℕ =>
      ((List.finRange n).map fun i => stableMapPsiPowerTotal F n β i (c i)).prod
    let x := (virtualFundamentalClass F n β).classes
    let test := (qrrFlowEvaluationPairing F n β a
      (gwVirtualDimension F n β - ∑ i, (b i : ℤ) - ((s+t : ℕ) : ℤ))).comp
        ((qrrFlowTwistingOperationTotal n β W hW B s).coeff u).val
    test (U (stableMapPsiPowerTotal F (n+1) β 0 j (Q (P b x))) -
      (if 1 ≤ j then ∑ i, U (S i (stableMapPsiPowerTotal F n β i (j-1) (P b x))) else 0)) =
      qrrFlowVirtualPairing F (n+1) β (Fin.cons (α := fun _ => ℕ) j b)
        (Fin.cons (α := fun _ => CohomologyRing F) (bundleChernCharacter F V l) a) s
        ((qrrFlowTwistingOperationTotal (n+1) β W hW B s).coeff u).val
        (virtualFundamentalClass F (n+1) β).classes -
      ∑ i, if 1 ≤ b i + j then
        qrrFlowVirtualPairing F n β (Function.update b i (b i + j - 1))
          (Function.update a i (bundleChernCharacter F V l * a i)) s
          ((qrrFlowTwistingOperationTotal n β W hW B s).coeff u).val x
        else 0 := by
  intro N hN M hM g flat pure hs hp push p ev G hg T Q S U P x test
  let c := Fin.cons (α := fun _ => ℕ) j b
  let P' := ((List.finRange (n+1)).map fun i => stableMapPsiPowerTotal F (n+1) β i (c i)).prod
  refine qrrFlowGRRTestDifference test _ (U (P' (virtualFundamentalClass F (n+1) β).classes))
    (fun i => 1 ≤ b i + j) (fun i => U (S i (P (Function.update b i (b i + j - 1)) x)))
    _ _ (qrrFlowGRRMarkedTest F n β stable σ hN hM flat pure hs U j b)
    (qrrFlowGRRLeading F n β hW B u s stable V l E r hr hV e a b j t ht hp) ?_
  intro i hi
  exact (congrArg test (qrrFlowGRRSectionCharacter F n β stable i (σ i) E r hr l (hs i) hp
    (P (Function.update b i (b i + j - 1)) x))).trans
      (qrrFlowGRRUpdated F n β hW B u s i V l E r hr hV e a b j t ht hi)

end HodgeAtoms
