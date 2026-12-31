module

public import HodgeAtoms.Nodes.«def».chow.stack_points_topology
import all HodgeAtoms.Nodes.«def».chow.stack_points_topology

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A subset of stack points is open exactly when its pullback to every scheme-valued chart is open. -/
theorem StackPoints.isOpen_iff_ofScheme {X : StackInGroupoids.{u}}
    {s : Set (StackPoints X)} :
    @IsOpen _ (StackPoints.instTopologicalSpace X) s ↔
      ∀ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) X),
        IsOpen ((StackPoints.ofScheme p) ⁻¹' s) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]

end HodgeAtoms.Stack
