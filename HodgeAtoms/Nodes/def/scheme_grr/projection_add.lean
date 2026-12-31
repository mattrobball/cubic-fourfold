module
public import HodgeAtoms.Nodes.«def».scheme_grr.projection_integral
public import HodgeAtoms.Nodes.«def».scheme_grr.projection_perfect

public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.Triangle
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.CriteriaQuasiCompact
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.PseudoCoherentThree.PseudoCoherentByPseudoCoherentTwists
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PerfectTwist
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
public import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.DerivedPushforwardTwist
public import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.FlatAndRelativeDimension
public import StacksFrontier.AlgebraicGeometry.UnboundedDerivedDirectImage.QuasiCoherence
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
public import Mathlib.NumberTheory.BernoulliPolynomials

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry (projectiveSpaceOver relativeDimension_projectiveSpaceOver
  derivedPushforwardModules RelativeDimension)
open Stacks.AlgebraicGeometry.ProjTwistTensorPow (twistOver)
open CategoryTheory.Pretriangulated
open Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)
open Stacks.Cohomology.PerfectComplexes (IsPerfect)
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

theorem projectionAdd (C : ChowSituation.{u}) {T : Scheme.{u}} (sT : T ⟶ C.S)
    [LocallyOfFiniteType sT] [CompactSpace T] (n : ℕ)
    [Flat (projectiveSpaceOver n T ↘ T)] [IsProper (projectiveSpaceOver n T ↘ T)]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} (twistOver n T 1)] (p : ℕ)
    (β : DirectSum ℤ fun j : ℤ => ℚ ⊗[ℤ] chowGroup C sT j) :
  let π := projectiveSpaceOver n T ↘ T
  let X := projectiveSpaceOver n T
  let R := derivedPushforwardModules π
  let P := fun K : DerivedCategory X.Modules =>
    ∀ (hc : HasDefinedChernClasses K) (hd : HasDefinedChernClasses (R.obj K)),
    rationalChowCap C (gysinSystemOfInvertible C) sT p
        (perfectChernCharacterComponent C sT hd p) β =
      projectionIntegral C sT n p β hc
  ∀ Δ : Triangle (DerivedCategory X.Modules), Δ ∈ distTriang _ →
    IsPerfect (X := X.toRingedSpace) Δ.obj₁ → IsPerfect (X := X.toRingedSpace) Δ.obj₂ →
    IsPerfect (X := X.toRingedSpace) Δ.obj₃ → P Δ.obj₁ → P Δ.obj₃ → P Δ.obj₂ := by
  intro π X R P
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π
  intro Δ hΔ h₁ h₂ h₃ hA hB d e
  have d₁ := hasDefinedChernClasses_of_compactSpace C (π ≫ sT) _ h₁
  have d₃ := hasDefinedChernClasses_of_compactSpace C (π ≫ sT) _ h₃
  have e₁ := hasDefinedChernClasses_of_compactSpace C sT _ (projectionPerfect π _ h₁)
  have e₃ := hasDefinedChernClasses_of_compactSpace C sT _ (projectionPerfect π _ h₃)
  have ha := perfectChernCharacter_triangle C ((projectiveSpaceOver n T ↘ T) ≫ sT) Δ hΔ h₁ h₂
    (.inr (.inr (.inr inferInstance))) d₁ d d₃
  have hb := perfectChernCharacter_triangle C sT (R.mapTriangle.obj Δ) (R.map_distinguished Δ hΔ)
    (projectionPerfect π _ h₁) (projectionPerfect π _ h₂)
    (.inr (.inr (.inr inferInstance))) e₁ e e₃
  simp only [projectionIntegral_eq, ha, hb, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
  have h := congrArg₂ (· + ·) (hA d₁ e₁) (hB d₃ e₃)
  simp only [projectionIntegral_eq] at h
  exact h

end HodgeAtoms.SchemeGRR
