module
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceSectionMultiplication

public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PerfectTwist
public import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.DerivedPushforwardTwist
public import StacksFrontier.AlgebraicGeometry.UnboundedDerivedDirectImage.QuasiCoherence
import HodgeAtoms.Nodes.«def».scheme_grr.projection_twist_equiv
import HodgeAtoms.Nodes.«def».scheme_grr.projection_twist_cancel

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Stacks Stacks.Chow
open Stacks.AlgebraicGeometry (projectiveSpaceOver)
open Stacks.AlgebraicGeometry.ProjTwistTensorPow (twistOver)
open Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)
open Stacks.Cohomology.PerfectComplexes (IsPerfect)
open scoped TensorProduct
open Stacks.AlgebraicGeometry (derivedPushforwardModules)
universe u
attribute [local instance 10000] HasDerivedCategory.standard

namespace HodgeAtoms.SchemeGRR

theorem projectionUntwist (T : Scheme.{u}) (n : ℕ)
    (K : DerivedCategory (projectiveSpaceOver n T).Modules) :
    Nonempty (derivedTwist K (twistOver n T 0) ≅ K) := by
  obtain ⟨F, _, _, h⟩ := projectionTwistEquiv (twistOver n T 0)
  have e := (projectionTwistCancel T n K 0 0).some
  rw [add_zero] at e
  exact ⟨F.functor.preimageIso ((h _).some ≪≫ e ≪≫ (h K).some.symm)⟩

end HodgeAtoms.SchemeGRR
