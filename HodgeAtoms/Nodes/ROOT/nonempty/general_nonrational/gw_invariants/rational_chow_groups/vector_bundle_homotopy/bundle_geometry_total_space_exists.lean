module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_augmentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_function_algebra_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_total_stack

public section

open CategoryTheory AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

/-- A constant-rank Cartesian module on a Deligne–Mumford stack has a total-space package with
zero section. -/
@[blueprint "bundle_geometry_total_space_exists"]
theorem bundleGeometry_totalSpaceExists (X : TauCeti.AlgebraicGeometry.StackInGroupoids.{u})
    (hX : IsDeligneMumford X) (r : ℕ) (E : StackFiniteLocallyFreeModule X)
    (hE : ∀ (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) (t : x.base),
      (E.pullback x).rank t = r) :
    Nonempty (AlgebraicVectorBundleTotalSpaceZeroSection X hX r E) := by
  obtain ⟨G⟩ := bundleGeometry_totalStackExists X hX r E hE
  obtain ⟨A⟩ := bundleGeometry_functionAlgebraExists G
  obtain ⟨B⟩ := bundleGeometry_augmentationExists A
  exact ⟨
    { total_is_dm := G.total_is_dm
      proj_zero := G.proj_zero
      rank_const := G.rank_const
      universal := G.universal
      represents := G.represents
      zero_universal := G.zero_universal
      algebra := A.algebra
      evaluate := A.evaluate
      isDirectImage := A.isDirectImage
      unit := A.unit
      unit_evaluate := A.unit_evaluate
      augmentation := B.augmentation
      augmentation_zero := B.augmentation_zero
      augmentation_unit := B.augmentation_unit
      chartAlgebra := B.chartAlgebra }⟩

end HodgeAtoms.Stack
