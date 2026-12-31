module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_function_algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_function_algebra_direct_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_function_algebra_unit

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

/-- A total-stack geography has a function-algebra package on the big fppf site of its base. -/
@[blueprint "bundle_geometry_function_algebra_exists"]
theorem bundleGeometry_functionAlgebraExists {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X}
    {r : ℕ} {E : StackFiniteLocallyFreeModule X} (G : BundleTotalGeography X hX r E) :
    Nonempty (BundleFunctionAlgebra G) := by
  obtain ⟨algebra, evaluate, isDirectImage⟩ := bundleGeometry_functionAlgebraDirectImage G
  obtain ⟨unit, unit_evaluate⟩ := bundleGeometry_functionAlgebraUnit G algebra evaluate isDirectImage
  exact ⟨⟨algebra, evaluate, isDirectImage, unit, unit_evaluate⟩⟩

end HodgeAtoms.Stack
