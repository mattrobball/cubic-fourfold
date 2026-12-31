module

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

def projectionIntegral (C : ChowSituation.{u}) {T : Scheme.{u}} (sT : T ⟶ C.S)
    [LocallyOfFiniteType sT] (n : ℕ)
    [Flat (projectiveSpaceOver n T ↘ T)] [IsProper (projectiveSpaceOver n T ↘ T)]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} (twistOver n T 1)] (p : ℕ)
    (β : DirectSum ℤ fun j : ℤ => ℚ ⊗[ℤ] chowGroup C sT j)
    {K : DerivedCategory (projectiveSpaceOver n T).Modules} (hc : HasDefinedChernClasses K) :
    DirectSum ℤ fun j : ℤ => ℚ ⊗[ℤ] chowGroup C sT j :=
  let π := projectiveSpaceOver n T ↘ T
  rationalProperChowPushforward C (π ≫ sT) sT (f := π) rfl
    (∑ q ∈ Finset.HasAntidiagonal.antidiagonal (p + n),
      rationalChowCap C (gysinSystemOfInvertible C) (π ≫ sT) q.1
        (perfectChernCharacterComponent C (π ≫ sT) hc q.1)
        (totalCap C (π ≫ sT) q.2 (chernEval C (π ≫ sT) (twistOver n T 1)
          ((bernoulli'PowerSeries ℚ ^ (n + 1)).multiplicativeSequence 1 q.2))
          (flatPull C sT π n (relativeDimension_projectiveSpaceOver n T) β)))

theorem projectionIntegral_eq (C : ChowSituation.{u}) {T : Scheme.{u}} (sT : T ⟶ C.S)
    [LocallyOfFiniteType sT] (n : ℕ)
    [Flat (projectiveSpaceOver n T ↘ T)] [IsProper (projectiveSpaceOver n T ↘ T)]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} (twistOver n T 1)] (p : ℕ)
    (β : DirectSum ℤ fun j : ℤ => ℚ ⊗[ℤ] chowGroup C sT j)
    {K : DerivedCategory (projectiveSpaceOver n T).Modules} (hc : HasDefinedChernClasses K) :
    projectionIntegral C sT n p β hc =
    let π := projectiveSpaceOver n T ↘ T
    rationalProperChowPushforward C (π ≫ sT) sT (f := π) rfl
      (∑ q ∈ Finset.HasAntidiagonal.antidiagonal (p + n),
      rationalChowCap C (gysinSystemOfInvertible C) (π ≫ sT) q.1
        (perfectChernCharacterComponent C (π ≫ sT) hc q.1)
        (totalCap C (π ≫ sT) q.2 (chernEval C (π ≫ sT) (twistOver n T 1)
          ((bernoulli'PowerSeries ℚ ^ (n + 1)).multiplicativeSequence 1 q.2))
          (flatPull C sT π n (relativeDimension_projectiveSpaceOver n T) β))) := by
  rw [projectionIntegral]

end HodgeAtoms.SchemeGRR
