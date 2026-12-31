module
import HodgeAtoms.Nodes.«def».scheme_grr.projection_zero
import HodgeAtoms.Nodes.«def».scheme_grr.projection_add
import HodgeAtoms.Nodes.«def».scheme_grr.projection_induction
import HodgeAtoms.Nodes.«def».scheme_grr.projection_generator
import HodgeAtoms.Nodes.«def».scheme_grr.projection_step
import HodgeAtoms.Nodes.«def».scheme_grr.twist_detects_zero
import HodgeAtoms.Nodes.«def».scheme_grr.projection_integral

public meta import HodgeAtoms.Blueprint.Attr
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
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- Riemann--Roch for the projection `π : ℙⁿ_T ⟶ T` and a perfect complex, in each degree:
`ch(Rπ_* K) ∩ β = π_* (ch(K) td(𝒪(1))^{n+1} ∩ π^* β)`. -/
@[blueprint "scheme_grr.projection"]
theorem projection (C : ChowSituation.{u}) {T : Scheme.{u}} (sT : T ⟶ C.S)
    [LocallyOfFiniteType sT] [CompactSpace T] (n : ℕ)
    [Flat (projectiveSpaceOver n T ↘ T)] [IsProper (projectiveSpaceOver n T ↘ T)]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} (twistOver n T 1)]
    (K : DerivedCategory (projectiveSpaceOver n T).Modules)
    (hK : Stacks.Cohomology.PerfectComplexes.IsPerfect
      (X := (projectiveSpaceOver n T).toRingedSpace) K)
    (hc : HasDefinedChernClasses K)
    (hd : HasDefinedChernClasses
      ((derivedPushforwardModules (projectiveSpaceOver n T ↘ T)).obj K)) (p : ℕ)
    (β : DirectSum ℤ fun j : ℤ => ℚ ⊗[ℤ] chowGroup C sT j) :
    let π := projectiveSpaceOver n T ↘ T
    rationalChowCap C (gysinSystemOfInvertible C) sT p
        (perfectChernCharacterComponent C sT hd p) β =
      rationalProperChowPushforward C (π ≫ sT) sT (f := π) rfl
        (∑ q ∈ Finset.HasAntidiagonal.antidiagonal (p + n),
          rationalChowCap C (gysinSystemOfInvertible C) (π ≫ sT) q.1
            (perfectChernCharacterComponent C (π ≫ sT) hc q.1)
            (totalCap C (π ≫ sT) q.2 (chernEval C (π ≫ sT) (twistOver n T 1)
              ((bernoulli'PowerSeries ℚ ^ (n + 1)).multiplicativeSequence 1 q.2))
              (flatPull C sT π n (relativeDimension_projectiveSpaceOver n T) β))) := by
  intro π
  let X := projectiveSpaceOver n T
  let R := derivedPushforwardModules π
  let P := fun K : DerivedCategory X.Modules =>
    ∀ (hc : HasDefinedChernClasses K) (hd : HasDefinedChernClasses (R.obj K)),
    rationalChowCap C (gysinSystemOfInvertible C) sT p
        (perfectChernCharacterComponent C sT hd p) β =
      projectionIntegral C sT n p β hc
  have : IsLocallyNoetherian C.S := C.isLocallyNoetherian
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian sT
  have ind := projectionInduction T n (twistDetectsZero T n) (projectionStep T n) P
    (projectionZero C sT n p β)
    (projectionGenerator C sT n p β)
    (projectionAdd C sT n p β)
  exact (ind K hK hc hd).trans (projectionIntegral_eq C sT n p β hc)
end HodgeAtoms.SchemeGRR
