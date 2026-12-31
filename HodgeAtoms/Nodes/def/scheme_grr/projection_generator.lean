module
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceSectionMultiplication

public import TauCeti.RingTheory.PowerSeries.CharacteristicSeries
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PerfectTwist
public import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.FlatAndRelativeDimension
public import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.DerivedPushforwardTwist
public import StacksFrontier.AlgebraicGeometry.UnboundedDerivedDirectImage.QuasiCoherence
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.PseudoCoherentThree.PseudoCoherentByPseudoCoherentTwists
public import StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.PerfectDerivedPullback
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.AdjunctionUnconditional
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.CriteriaQuasiCompact
import HodgeAtoms.Nodes.«def».scheme_grr.projection_perfect
import HodgeAtoms.Nodes.«def».scheme_grr.projection_chern_zero
public import HodgeAtoms.Nodes.«def».scheme_grr.projection_integral
import HodgeAtoms.Nodes.«def».scheme_grr.projection_twist_zero
import HodgeAtoms.Nodes.«def».scheme_grr.projection_twist_negative
import HodgeAtoms.Nodes.«def».scheme_grr.projection_tensor_cap
import HodgeAtoms.Nodes.«def».scheme_grr.projection_push_cap
import HodgeAtoms.Nodes.«def».scheme_grr.negative_twist_todd
import HodgeAtoms.Nodes.«def».scheme_grr.projection_hyperplane
import HodgeAtoms.Nodes.«def».scheme_grr.projection_convolution
import HodgeAtoms.Nodes.«def».scheme_grr.projection_line_cap
import HodgeAtoms.Nodes.«def».scheme_grr.projection_todd_cap

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Stacks Stacks.Chow
open Stacks.AlgebraicGeometry (projectiveSpaceOver)
open Stacks.AlgebraicGeometry.ProjTwistTensorPow (twistOver)
open Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)
open Stacks.Cohomology.PerfectComplexes (IsPerfect)
open scoped TensorProduct
open Stacks.AlgebraicGeometry (relativeDimension_projectiveSpaceOver)
open Stacks.AlgebraicGeometry (derivedPushforwardModules)
universe u
attribute [local instance 10000] HasDerivedCategory.standard
open PowerSeries

namespace HodgeAtoms.SchemeGRR

theorem projectionGenerator (C : ChowSituation.{u}) {T : Scheme.{u}} (sT : T ⟶ C.S)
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
  let gen := fun (i : ℕ) (E : DerivedCategory T.Modules) =>
    derivedTwist ((derivedPullback π.toLRSHom.toShHom).obj E) (twistOver n T (-(i : ℤ)))
  ∀ i ≤ n, ∀ E, IsPerfect (X := T.toRingedSpace) E →
    IsPerfect (X := X.toRingedSpace) (gen i E) → P (gen i E) := by
  intro π X R P gen i hi E hE hg hc hd
  have d := hasDefinedChernClasses_of_compactSpace C sT E hE
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π
  have dl := hasDefinedChernClasses_of_compactSpace C (π ≫ sT) _
    (isPerfect_singleZero (twistOver n T (-(i : ℤ))))
  let A := fun a : ℕ => rationalChowCap C (gysinSystemOfInvertible C) (π ≫ sT) a
    (perfectChernCharacterComponent C (π ≫ sT) (d.derivedPullback π) a)
  let B := fun a : ℕ => rationalChowCap C (gysinSystemOfInvertible C) sT a
    (perfectChernCharacterComponent C sT d a)
  let H := rationalChowCap C (gysinSystemOfInvertible C) (π ≫ sT) 1
    ((1 : ℚ) ⊗ₜ[ℤ] GenuineChern.firstChernClass C (π ≫ sT) (twistOver n T 1))
  let f := rationalProperChowPushforward C (π ≫ sT) sT (f := π) rfl
  let x := flatPull C sT π n (relativeDimension_projectiveSpaceOver n T) β
  let a := (rescale (-1 : ℚ) (exp ℚ)) ^ i
  let b := bernoulli'PowerSeries ℚ ^ (n+1)
  have he : ∀ j : ℕ, rationalChowCap C (gysinSystemOfInvertible C) (π ≫ sT) j
      (perfectChernCharacterComponent C (π ≫ sT) hc j) =
      ∑ r ∈ Finset.HasAntidiagonal.antidiagonal j, A r.1 * (coeff r.2 a • H ^ r.2) := by
    intro j
    refine (projectionTensorCap C (π ≫ sT) (d.derivedPullback π) dl j).trans ?_
    refine Finset.sum_congr rfl fun r _ => congrArg (fun z => A r.1 * z) ?_
    exact projectionLineCap C sT n i r.2 dl
  have hsum := projectionConvolution p n A B H f x β a b
    (projectionPushCap C sT π E d) (projectionHyperplane C sT n β)
  have hi' : projectionIntegral C sT n p β hc = (if i = 0 then (1 : ℚ) else 0) • B p β := by
    rw [projectionIntegral_eq]
    refine Eq.trans ?_ (hsum.trans (congrArg (fun c : ℚ => c • B p β) (negativeTwistTodd n i hi)))
    apply congrArg f
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [he q.1, projectionToddCap C (π ≫ sT) (twistOver n T 1) b q.2]
  rw [hi']
  by_cases hz : i = 0
  · subst i
    have e : R.obj (gen 0 E) ≅ E := by
      change R.obj (derivedTwist _ (twistOver n T (-((0 : ℕ) : ℤ)))) ≅ _
      rw [Nat.cast_zero, neg_zero]
      exact (projectionTwistZero T n E hE).some
    rw [if_pos rfl, one_smul, show perfectChernCharacterComponent C sT hd p =
      perfectChernCharacterComponent C sT d p from
        congrFun (perfectChernCharacter_congr C sT hd d e) p]
  · rw [if_neg hz, zero_smul, projectionChernZero C sT _ (projectionPerfect π _ hg)
      (projectionTwistNegative T n i (by omega) hi E hE) hd, map_zero, LinearMap.zero_apply]

end HodgeAtoms.SchemeGRR
