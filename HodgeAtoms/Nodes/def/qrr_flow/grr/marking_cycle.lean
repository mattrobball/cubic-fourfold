module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marking_formula
public import Mathlib.NumberTheory.Bernoulli

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)
open Stack QRR
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))

/-- Smooth contribution corrected by sections, after capping by old markings. -/
def qrrFlowGRRMarkingCycle (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : H₂(F)) (stable : β ≠ 0 ∨ 3 ≤ n)
    (σ : ∀ i : Fin n, ForgettingMarkedSection F n β stable i)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r)
    (b : Fin n → ℕ) (j l : ℕ) :
    let N := stableMapDMRealization F n β
    let hN := stableMapDMRealization_dm F n β
    let M := stableMapDMRealization F (n+1) β
    let hM := stableMapDMRealization_dm F (n+1) β
    let g := (actualStabilizationStableRange F n β stable).2.val.2.1
    ∀ (flat : IsFlatMorphismDMStacks g.left) (pure : IsPureRelativeDimensionDMStacks g.left 1)
      (hs : ∀ i, IsProperMorphismDMStacks hN hM (σ i).hom)
      (hp : IsProperMorphismDMStacks hM hN g),
    CH[N] := by
  intro N hN M hM g flat pure hs hp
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
  exact U (stableMapPsiPowerTotal F (n+1) β 0 j (Q (P b x))) -
    (if 1 ≤ j then ∑ i, U (S i (stableMapPsiPowerTotal F n β i (j-1) (P b x))) else 0)

/-- Apply a rational Chow test to the Bernoulli expansion. -/
theorem qrrFlowGRRChowTest {X : Type*} [AddCommGroup X] [Module ℚ X]
    (f : X →ₗ[ℚ] ℂ) (t D : ℕ) (x : X) (y z : ℕ → ℕ → X)
    (h : x = ∑ w : Fin (t+2),
      let j := w.val
      let l := t + 1 - j
      if l ≤ D then (bernoulli j / (j.factorial : ℚ)) • (y j l + z j l) else 0) :
    f x = ∑ w : Fin (t+2),
      let j := w.val
      let l := t + 1 - j
      if l ≤ D then ((bernoulli j : ℂ) / (j.factorial : ℂ)) * (f (y j l) + f (z j l)) else 0 := by
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  dsimp only
  split
  · rw [map_smul, map_add, Rat.smul_def, Rat.cast_div, Rat.cast_natCast]
  · exact map_zero f

/-- Sum the corrected smooth contribution over all represented degrees. -/
theorem qrrFlowGRRMarkingSum (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (d : effectiveNumericalCurveClasses F.over.hom)
    {W : Finset ℤ} (hW : 0 ∉ W) (B : W → FiniteLocallyFreeSheaf F.scheme) (u s : ℕ)
    (V : FiniteLocallyFreeSheaf F.scheme) (l : ℕ)
    (a : Fin n → CohomologyRing F) (b : Fin n → ℕ) (j : ℕ) :
    let A := fun (m : ℕ) (k : Fin m → ℕ) (c : Fin m → CohomologyRing F) (β : H₂(F)) =>
      qrrFlowVirtualPairing F m β k c s ((qrrFlowTwistingOperationTotal m β W hW B s).coeff u).val
        (virtualFundamentalClass F m β).classes
    let P := fun m k c => ((((qrrFlowTwistedCorrelator F W hW B m k).2 d) c).coeff u).coeff s
    (∑ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
      (A (n+1) (Fin.cons (α := fun _ => ℕ) j b)
        (Fin.cons (α := fun _ => CohomologyRing F) (bundleChernCharacter F V l) a) β -
        ∑ i, if 1 ≤ b i + j then
          A n (Function.update b i (b i + j - 1))
            (Function.update a i (bundleChernCharacter F V l * a i)) β else 0)) =
      P (n+1) (Fin.cons (α := fun _ => ℕ) j b)
        (Fin.cons (α := fun _ => CohomologyRing F) (bundleChernCharacter F V l) a) -
      ∑ i, if 1 ≤ b i + j then
        P n (Function.update b i (b i + j - 1))
          (Function.update a i (bundleChernCharacter F V l * a i)) else 0 := by
  intro A P
  rw [Finset.sum_sub_distrib, Finset.sum_comm (s := (representedStableMapHomologyClasses_finite F d).toFinset)
    (t := Finset.univ)]
  refine congrArg₂ (· - ·) (qrrFlowGRRNumerical F hW B _ d _ _ u s).symm ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : 1 ≤ b i + j
  · simp only [if_pos hi]
    exact (qrrFlowGRRNumerical F hW B _ d _ _ u s).symm
  · simp only [if_neg hi, Finset.sum_const_zero]

end HodgeAtoms
