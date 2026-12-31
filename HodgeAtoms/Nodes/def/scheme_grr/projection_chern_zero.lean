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

theorem projectionChernZero (C : ChowSituation.{u}) {X : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] [CompactSpace X] (K : DerivedCategory X.Modules)
    (hK : IsPerfect (X := X.toRingedSpace) K) (hz : IsZero K)
    (hc : HasDefinedChernClasses K) (p : ℕ) :
    perfectChernCharacterComponent C sX hc p = 0 := by
  let Δ : Triangle (DerivedCategory X.Modules) := Triangle.mk (𝟙 K) (0 : K ⟶ K) 0
  have hΔ : Δ ∈ distTriang _ := (Triangle.distinguished_iff_of_isZero₃ Δ hz).2
    (show IsIso (𝟙 K) by infer_instance)
  have h := perfectChernCharacter_triangle C sX Δ hΔ hK hK
    (.inr (.inr (.inr inferInstance))) hc hc hc p
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

end HodgeAtoms.SchemeGRR
