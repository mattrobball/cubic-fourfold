module
public import HodgeAtoms.Nodes.«def».scheme_grr.projection_integral
public import HodgeAtoms.Nodes.«def».scheme_grr.projection_chern_zero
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

theorem projectionZero (C : ChowSituation.{u}) {T : Scheme.{u}} (sT : T ⟶ C.S)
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
  ∀ M : DerivedCategory X.Modules, IsPerfect (X := X.toRingedSpace) M → IsZero M → P M := by
  intro π X R P
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π
  intro M hM hz h₁ h₂
  have ha := projectionChernZero C ((projectiveSpaceOver n T ↘ T) ≫ sT) M hM hz h₁
  have hb := projectionChernZero C sT _ (projectionPerfect π M hM) (R.map_isZero hz) h₂
  rw [projectionIntegral_eq]
  simp only [ha, hb, map_zero, LinearMap.zero_apply, Finset.sum_const_zero]

end HodgeAtoms.SchemeGRR
