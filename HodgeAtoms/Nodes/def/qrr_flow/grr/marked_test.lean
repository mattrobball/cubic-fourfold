module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marked_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension.api
import HodgeAtoms.Nodes.«def».qrr_flow.virtual_pair.api

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
set_option backward.isDefEq.respectTransparency false

/-- Flat pullback along first-mark forgetting takes the total virtual class
to the total virtual class with the additional marking. -/
theorem qrrFlowGRRVirtualPull (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (stable : β ≠ 0 ∨ 3 ≤ n) :
    let M := stableMapDMRealization Y n β
    let N := stableMapDMRealization Y (n+1) β
    let q := (actualStabilizationStableRange Y n β stable).2.val.2.1
    ∀ (hM : IsSeparatedDMFiniteType M) (hN : IsSeparatedDMFiniteType N)
      (flat : IsFlatMorphismDMStacks q.left) (pure : IsPureRelativeDimensionDMStacks q.left 1),
    let Q : CH[M] →ₗ[ℚ] CH[N] := DirectSum.toModule ℚ ℤ _ fun m =>
      (DirectSum.lof ℚ ℤ _ (m + ((1 : ℕ) : ℤ))).comp (rationalChowFlatPullback hN hM q flat 1 pure m)
    Q (virtualFundamentalClass Y n β).classes = (virtualFundamentalClass Y (n+1) β).classes := by
  intro M N q hM hN flat pure Q
  obtain ⟨_, _, _, _, _, hv, _⟩ := unitForgetting Y n β stable
  rw [qrrFlowVirtualClass_lof Y n β, qrrFlowVirtualClass_lof Y (n+1) β]
  dsimp only [Q]
  rw [DirectSum.toModule_lof, LinearMap.comp_apply, gwVirtualDimension_succ]
  exact congrArg (DirectSum.lof ℚ ℤ (rationalChowGroup N.X) (gwVirtualDimension Y n β + 1))
    (hv (gwVirtualDimension Y n β))

/-- Projection of two correction sums along a common linear map, with
separate support conditions for the two sums. -/
theorem qrrFlowGRRMapCorrections {X Z : Type*} [AddCommGroup X] [Module ℚ X]
    [AddCommGroup Z] [Module ℚ Z] {n : ℕ}
    (S : Fin n → X →ₗ[ℚ] Z) (T : Z →ₗ[ℚ] X) (R : Fin n → Module.End ℚ X)
    (project : ∀ i z, T (S i z) = R i z)
    (j : ℕ) (b : Fin n → ℕ) (a c : Z) (f g : Fin n → X)
    (h : a - (if 1 ≤ j then ∑ i, S i (f i) else 0) =
      c - ∑ i, if 1 ≤ b i + j then S i (g i) else 0) :
    T a - (if 1 ≤ j then ∑ i, R i (f i) else 0) =
      T c - ∑ i, if 1 ≤ b i + j then R i (g i) else 0 := by
  simpa only [map_sub, apply_ite, map_sum, map_zero, project] using congrArg T h

/-- For a linear test on the extra-mark space, apply the full descendant
product directly to the virtual class there. The two correction sums
are evaluated by the restrictions of that test to the sections. -/
theorem qrrFlowGRRMarkedTest (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (stable : β ≠ 0 ∨ 3 ≤ n)
    (s : ∀ i : Fin n, ForgettingMarkedSection Y n β stable i) :
    let M := stableMapDMRealization Y n β
    let N := stableMapDMRealization Y (n+1) β
    let q := (actualStabilizationStableRange Y n β stable).2.val.2.1
    ∀ (hM : IsSeparatedDMFiniteType M) (hN : IsSeparatedDMFiniteType N)
      (flat : IsFlatMorphismDMStacks q.left) (pure : IsPureRelativeDimensionDMStacks q.left 1)
      (hs : ∀ i, IsProperMorphismDMStacks hM hN (s i).hom)
      (T : CH[N] →ₗ[ℚ] CH[M]) (j : ℕ) (b : Fin n → ℕ),
    let Q : CH[M] →ₗ[ℚ] CH[N] := DirectSum.toModule ℚ ℤ _ fun m =>
      (DirectSum.lof ℚ ℤ _ (m + ((1 : ℕ) : ℤ))).comp (rationalChowFlatPullback hN hM q flat 1 pure m)
    let S (i : Fin n) : CH[M] →ₗ[ℚ] CH[N] := DirectSum.toModule ℚ ℤ _ fun m =>
      (DirectSum.lof ℚ ℤ _ m).comp (chowProperPushforward ℂ m hM hN (s i).hom (hs i))
    let res (i : Fin n) := T.comp (S i)
    let P := fun c : Fin n → ℕ =>
      ((List.finRange n).map fun i => stableMapPsiPowerTotal Y n β i (c i)).prod
    let P' := ((List.finRange (n+1)).map fun i =>
      stableMapPsiPowerTotal Y (n+1) β i (Fin.cons (α := fun _ => ℕ) j b i)).prod
    let x := (virtualFundamentalClass Y n β).classes
    let y := (virtualFundamentalClass Y (n+1) β).classes
    T (stableMapPsiPowerTotal Y (n+1) β 0 j (Q (P b x))) -
        (if 1 ≤ j then ∑ i, res i (stableMapPsiPowerTotal Y n β i (j-1) (P b x)) else 0) =
      T (P' y) -
        ∑ i, if 1 ≤ b i + j then res i (P (Function.update b i (b i + j - 1)) x) else 0 := by
  intro M N q hM hN flat pure hs T j b Q S res P P' x y
  have e : Q x = y := qrrFlowGRRVirtualPull Y n β stable hM hN flat pure
  have h := qrrFlowGRRMarkedClass Y n β stable s hM hN flat pure hs j b x
  refine qrrFlowGRRMapCorrections S T res (fun _ _ => rfl) j b
    (stableMapPsiPowerTotal Y (n+1) β 0 j (Q (P b x))) (P' y)
    (fun i => stableMapPsiPowerTotal Y n β i (j-1) (P b x))
    (fun i => P (Function.update b i (b i + j - 1)) x) ?_
  rw [← e]
  exact h

end HodgeAtoms.Stack
