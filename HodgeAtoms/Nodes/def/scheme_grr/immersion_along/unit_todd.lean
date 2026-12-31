module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.PowerSeries.Inverse

public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionDeformationChernQ

import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.projected
import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.koszul_cap
import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.twist_projection

public noncomputable section
open Stacks.ProjectiveCompletion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- On the base changed completion of a rank r vector bundle the projected degree p character of the structure sheaf of the zero section vanishes for p below r. For p at least r it acts by the inverse Todd component of degree p-r on the projection of the signed Koszul top cap. -/
theorem completionUnitTodd (C : ChowSituation.{u}) {Z Y : Scheme.{u}} (sZ : Z ⟶ C.S)
    [LocallyOfFiniteType sZ] [CompactSpace Z] (y : Y ⟶ Z) [LocallyOfFiniteType y] [CompactSpace Y]
    (A : Z.Modules) {r : ℕ} [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} A r]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} A] (N : Z.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} N] (eN : N ≅ A)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} ((Scheme.Modules.pullback y).obj N)]
    (p : ℕ) (k : ℤ) (a : ℚ) :
    let B := dualSheaf A
    let π := projectiveCompletionProj B
    letI := flat_projectiveCompletionProj B r
    letI := locallyOfFiniteType_projectiveCompletionProj B r
    let u := pullback.snd y π
    let v := pullback.fst y π
    letI := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank (koszulModule B) r u
    let hπ := pullback_fst_comp_eq_pullback_snd_comp C sZ (y ≫ sZ) y rfl B
    ∀ (γ : chowGroup C (u ≫ π ≫ sZ) k),
      DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (y ≫ sZ) j) (k - p)
        (((p.factorial : ℚ)⁻¹ * a) ⊗ₜ chowPush C (u ≫ π ≫ sZ) (y ≫ sZ) v hπ (k - p)
          ((perfectPowerSumComponent C (π ≫ sZ) (hasDefinedChernClasses_pushforward_zeroSection B r) p).idRule C _ (gysinSystemOfInvertible C) u k γ)) =
        if r ≤ p then (totalCap C (y ≫ sZ) (p - r)
                (chernEval C (y ≫ sZ)
                  ((Scheme.Modules.pullback y).obj N)
                  ((bernoulli'PowerSeries ℚ)⁻¹.multiplicativeSequence r (p - r)))
                (DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (y ≫ sZ) j)
                  (k - r) (a ⊗ₜ chowPush C (u ≫ π ≫ sZ) (y ≫ sZ) v hπ (k - r)
          (((-1 : ℤ) ^ r) • GenuineChern.chernCap C r (u ≫ π ≫ sZ)
            ((Scheme.Modules.pullback u).obj (koszulModule B)) k (Fin.last r) γ)))) else 0 := by
  let B := dualSheaf A
  let π := projectiveCompletionProj B
  let := flat_projectiveCompletionProj B r
  let := locallyOfFiniteType_projectiveCompletionProj B r
  let u := pullback.snd y π
  let v := pullback.fst y π
  let := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank (koszulModule B) r u
  let := Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{u,u,u}
    (koszulModule B) r
  let hπ := pullback_fst_comp_eq_pullback_snd_comp C sZ (y ≫ sZ) y rfl B
  dsimp only
  intro γ
  have hF := hasDefinedChernClasses_pushforward_zeroSection B r
  refine (powerSumProjected C (π ≫ sZ) (y ≫ sZ) u v hπ hF p k a γ).trans ?_
  refine (congrArg (rationalProperChowPushforward C (u ≫ π ≫ sZ) (y ≫ sZ) (f := v) hπ)
    (koszulCharacterCap C (π ≫ sZ) u (koszulModule B) r
      (koszulResolutionZeroSection B r) hF p k a γ)).trans ?_
  by_cases h : r ≤ p
  · simp only [ite_eq_left h]
    exact koszulTwistProjection C sZ y A (r := r) N eN
      ((bernoulli'PowerSeries ℚ)⁻¹.multiplicativeSequence r (p - r)) (p - r) k a γ
  · simp only [ite_eq_right h, map_zero]

end HodgeAtoms.SchemeGRR
