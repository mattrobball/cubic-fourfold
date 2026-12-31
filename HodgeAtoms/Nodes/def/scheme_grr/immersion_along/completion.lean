module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.PowerSeries.Inverse

public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionDeformationChernQ

import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.offset
import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.convolution
import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.unit_todd

public noncomputable section
open Stacks.ProjectiveCompletion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- The Koszul character calculation on a projective completion after base change. -/
theorem zeroSectionCompletionCap (C : ChowSituation.{u}) {Z Y : Scheme.{u}} (sZ : Z ⟶ C.S)
    [LocallyOfFiniteType sZ] [CompactSpace Z] (y : Y ⟶ Z) [LocallyOfFiniteType y] [CompactSpace Y]
    (A : Z.Modules) {r : ℕ} [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} A r]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} A] (N : Z.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} N] (eN : N ≅ A)
    (G : Z.Modules) [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} G]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} ((Scheme.Modules.pullback y).obj N)]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} ((Scheme.Modules.pullback y).obj G)]
    (p : ℕ) (k : ℤ) (a : ℚ) :
    let B := dualSheaf A
    let π := projectiveCompletionProj B
    letI := flat_projectiveCompletionProj B r
    letI := locallyOfFiniteType_projectiveCompletionProj B r
    let u := pullback.snd y π
    let v := pullback.fst y π
    letI := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank (koszulModule B) r u
    let hπ := pullback_fst_comp_eq_pullback_snd_comp C sZ (y ≫ sZ) y rfl B
    ∀ (hF : HasDefinedChernClasses ((DerivedCategory.singleFunctor (projectiveCompletion B).Modules 0).obj
      ((Scheme.Modules.pushforward (Stacks.ProjectiveCompletion.zeroSection B)).obj
        ((Scheme.Modules.pullback (Stacks.ProjectiveCompletion.zeroSection B ≫ projectiveCompletionProj B)).obj G))))
      (γ : chowGroup C (u ≫ π ≫ sZ) k),
      DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (y ≫ sZ) j) (k - p)
        (((p.factorial : ℚ)⁻¹ * a) ⊗ₜ chowPush C (u ≫ π ≫ sZ) (y ≫ sZ) v hπ (k - p)
          ((perfectPowerSumComponent C (π ≫ sZ) hF p).idRule C _ (gysinSystemOfInvertible C) u k γ)) =
      if r ≤ p then
        (∑ q ∈ Finset.HasAntidiagonal.antidiagonal (p - r),
            rationalChowCap C (gysinSystemOfInvertible C) (y ≫ sZ) q.1
              (chernCharacterOfFiniteLocallyFree C (y ≫ sZ)
                ((Scheme.Modules.pullback y).obj G) q.1)
              (totalCap C (y ≫ sZ) q.2
                (chernEval C (y ≫ sZ)
                  ((Scheme.Modules.pullback y).obj N)
                  ((bernoulli'PowerSeries ℚ)⁻¹.multiplicativeSequence r q.2))
                (DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (y ≫ sZ) j)
                  (k - r) (a ⊗ₜ chowPush C (u ≫ π ≫ sZ) (y ≫ sZ) v hπ (k - r)
          (((-1 : ℤ) ^ r) • GenuineChern.chernCap C r (u ≫ π ≫ sZ)
            ((Scheme.Modules.pullback u).obj (koszulModule B)) k (Fin.last r) γ)))))
      else 0 := by
  let B := dualSheaf A
  let π := projectiveCompletionProj B
  let := flat_projectiveCompletionProj B r
  let := locallyOfFiniteType_projectiveCompletionProj B r
  let u := pullback.snd y π
  let v := pullback.fst y π
  let := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank (koszulModule B) r u
  let hπ := pullback_fst_comp_eq_pullback_snd_comp C sZ (y ≫ sZ) y rfl B
  dsimp only
  intro hF γ
  refine (completionBundleConvolution C sZ y A (r := r) G p k a hF γ).trans ?_
  exact sumAntidiagonalOffset r p
    (fun j => rationalChowCap C (gysinSystemOfInvertible C) (y ≫ sZ) j
              (chernCharacterOfFiniteLocallyFree C (y ≫ sZ)
                ((Scheme.Modules.pullback y).obj G) j))
    (fun j => DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (y ≫ sZ) j) (k - j)
        (((j.factorial : ℚ)⁻¹ * a) ⊗ₜ chowPush C (u ≫ π ≫ sZ) (y ≫ sZ) v hπ (k - j)
          ((perfectPowerSumComponent C (π ≫ sZ) (hasDefinedChernClasses_pushforward_zeroSection B r) j).idRule C _ (gysinSystemOfInvertible C) u k γ)))
    (fun j => (totalCap C (y ≫ sZ) j
                (chernEval C (y ≫ sZ)
                  ((Scheme.Modules.pullback y).obj N)
                  ((bernoulli'PowerSeries ℚ)⁻¹.multiplicativeSequence r j))
                (DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (y ≫ sZ) j)
                  (k - r) (a ⊗ₜ chowPush C (u ≫ π ≫ sZ) (y ≫ sZ) v hπ (k - r)
          (((-1 : ℤ) ^ r) • GenuineChern.chernCap C r (u ≫ π ≫ sZ)
            ((Scheme.Modules.pullback u).obj (koszulModule B)) k (Fin.last r) γ)))))
    (fun j => completionUnitTodd C sZ y A (r := r) N eN j k a γ)

end HodgeAtoms.SchemeGRR
