module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.PowerSeries.Inverse

public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionDeformationChernQ

import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.projected
import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.tensor_push
import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.twist_iso
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.CriteriaQuasiCompact
import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.WhitneyHomotopy

public noncomputable section
open Stacks.ProjectiveCompletion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- On the base changed completion, projection of the Chern character of a bundle pushed forward from the zero section is the convolution of the Chern character of the pulled back bundle with the projection of the character for the zero section structure sheaf. The formula is evaluated on a rational multiple of one integral cycle. -/
theorem completionBundleConvolution (C : ChowSituation.{u}) {Z Y : Scheme.{u}} (sZ : Z ⟶ C.S)
    [LocallyOfFiniteType sZ] [CompactSpace Z] (y : Y ⟶ Z) [LocallyOfFiniteType y] [CompactSpace Y]
    (A : Z.Modules) {r : ℕ} [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} A r]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} A]
    (G : Z.Modules) [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} G]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} ((Scheme.Modules.pullback y).obj G)]
    (p : ℕ) (k : ℤ) (a : ℚ) :
    let B := dualSheaf A
    let π := projectiveCompletionProj B
    letI := flat_projectiveCompletionProj B r
    letI := locallyOfFiniteType_projectiveCompletionProj B r
    let u := pullback.snd y π
    let v := pullback.fst y π
    let hπ := pullback_fst_comp_eq_pullback_snd_comp C sZ (y ≫ sZ) y rfl B
    ∀ (hF : HasDefinedChernClasses ((DerivedCategory.singleFunctor (projectiveCompletion B).Modules 0).obj
      ((Scheme.Modules.pushforward (Stacks.ProjectiveCompletion.zeroSection B)).obj
        ((Scheme.Modules.pullback (Stacks.ProjectiveCompletion.zeroSection B ≫ projectiveCompletionProj B)).obj G))))
      (γ : chowGroup C (u ≫ π ≫ sZ) k),
      DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (y ≫ sZ) j) (k - p)
        (((p.factorial : ℚ)⁻¹ * a) ⊗ₜ chowPush C (u ≫ π ≫ sZ) (y ≫ sZ) v hπ (k - p)
          ((perfectPowerSumComponent C (π ≫ sZ) hF p).idRule C _ (gysinSystemOfInvertible C) u k γ)) =
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p,
          rationalChowCap C (gysinSystemOfInvertible C) (y ≫ sZ) q.1
              (chernCharacterOfFiniteLocallyFree C (y ≫ sZ)
                ((Scheme.Modules.pullback y).obj G) q.1)
            (DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (y ≫ sZ) j) (k - q.2)
        (((q.2.factorial : ℚ)⁻¹ * a) ⊗ₜ chowPush C (u ≫ π ≫ sZ) (y ≫ sZ) v hπ (k - q.2)
          ((perfectPowerSumComponent C (π ≫ sZ) (hasDefinedChernClasses_pushforward_zeroSection B r) q.2).idRule C _ (gysinSystemOfInvertible C) u k γ))) := by
  let B := dualSheaf A
  let π := projectiveCompletionProj B
  let := flat_projectiveCompletionProj B r
  let := locallyOfFiniteType_projectiveCompletionProj B r
  let u := pullback.snd y π
  let v := pullback.fst y π
  let hπ := pullback_fst_comp_eq_pullback_snd_comp C sZ (y ≫ sZ) y rfl B
  dsimp only
  intro hF γ
  let H := (Scheme.Modules.pullback y).obj G
  have hH : HasDefinedChernClasses ((DerivedCategory.singleFunctor Y.Modules 0).obj H) :=
    hasDefinedChernClasses_of_compactSpace C (y ≫ sZ) _ (isPerfect_of_iso_singleFunctor H (Iso.refl _))
  obtain ⟨e⟩ := zeroSectionTwistIso (Stacks.ProjectiveCompletion.zeroSection B) π u v y pullback.condition G
  have hL := hasDefinedChernClasses_pushforward_zeroSection B r
  refine (powerSumProjected C (π ≫ sZ) (y ≫ sZ) u v hπ hF p k a γ).trans ?_
  refine (tensorPushConvolution C (u ≫ π ≫ sZ) (y ≫ sZ) v hπ H hH
    (hF.derivedPullback u) (hL.derivedPullback u) e p _).trans ?_
  refine Finset.sum_congr rfl fun q _ => ?_
  exact congrArg (rationalChowCap C (gysinSystemOfInvertible C) (y ≫ sZ) q.1
    (chernCharacterOfFiniteLocallyFree C (y ≫ sZ) H q.1))
    (powerSumProjected C (π ≫ sZ) (y ≫ sZ) u v hπ hL q.2 k a γ).symm

end HodgeAtoms.SchemeGRR
