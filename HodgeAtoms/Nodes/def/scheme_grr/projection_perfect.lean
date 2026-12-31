module

public import StacksFrontier.AlgebraicGeometry.Perfect.RelativelyPerfectProperPushforwardBaseChange
import StacksFrontier.AlgebraicGeometry.Perfect.RelativelyPerfectPerfectObjectsCanonical

public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks
open Stacks.AlgebraicGeometry (derivedPushforwardModules)
open Stacks.Cohomology.PerfectComplexes (IsPerfect)

universe u
namespace HodgeAtoms.SchemeGRR
attribute [local instance 10000] HasDerivedCategory.standard

theorem projectionPerfect {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] [Flat f]
    [LocallyOfFinitePresentation f] (K : DerivedCategory X.Modules)
    (hK : IsPerfect (X := X.toRingedSpace) K) :
    IsPerfect (X := Y.toRingedSpace) ((derivedPushforwardModules f).obj K) := by
  apply Stacks.AlgebraicGeometry.RelativelyPerfectProperPushforward.isPerfect_derivedPushforward_of_isPerfectRelativeTo_of_flat f K
  exact Stacks.AlgebraicGeometry.Scheme.Hom.isPerfectRelativeTo_canonical_of_isPerfect f K hK


end HodgeAtoms.SchemeGRR
