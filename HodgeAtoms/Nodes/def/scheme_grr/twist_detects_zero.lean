module

public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PerfectTwist
public import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.DerivedPushforwardTwist
public import StacksFrontier.AlgebraicGeometry.UnboundedDerivedDirectImage.QuasiCoherence
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceBaseChange.Basic
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.PseudoCoherentThree.PseudoCoherentByPseudoCoherentTwists
public import StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.PerfectDerivedPullback
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.AdjunctionUnconditional
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.CriteriaQuasiCompact
import HodgeAtoms.Nodes.«def».scheme_grr.projection_cover_zero
import HodgeAtoms.Nodes.«def».scheme_grr.twist_detects_zero_affine
import HodgeAtoms.Nodes.«def».scheme_grr.projection_twist_base_change

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Stacks Stacks.Chow
open Stacks.AlgebraicGeometry (projectiveSpaceOver)
open Stacks.AlgebraicGeometry.ProjTwistTensorPow (twistOver)
open Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)
open Stacks.Cohomology.PerfectComplexes (IsPerfect)
open scoped TensorProduct
open Stacks.AlgebraicGeometry (derivedPushforwardModules)
open Stacks.AlgebraicGeometry (projectiveSpaceOverMap)
universe u
attribute [local instance 10000] HasDerivedCategory.standard

namespace HodgeAtoms.SchemeGRR

theorem twistDetectsZero (T : Scheme.{u}) (n : ℕ) [Flat (projectiveSpaceOver n T ↘ T)] [IsProper (projectiveSpaceOver n T ↘ T)] (K : DerivedCategory (projectiveSpaceOver n T).Modules)
    (hK : IsPerfect (X := (projectiveSpaceOver n T).toRingedSpace) K)
    (h : ∀ i : ℕ, i ≤ n → IsZero ((derivedPushforwardModules (projectiveSpaceOver n T ↘ T)).obj
      (derivedTwist K (twistOver n T (i : ℤ))))) : IsZero K := by
  apply projectionCoverZero T n K
  intro V _ g _
  apply twistDetectsZeroAffine V n
  · exact Stacks.AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.isPerfect_derivedPullback
      (projectiveSpaceOverMap n g).toLRSHom.toShHom K hK
  · intro i hi
    exact projectionTwistBaseChange T n K hK _ (h i hi) V g

end HodgeAtoms.SchemeGRR
