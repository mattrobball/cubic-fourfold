module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_augmentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_function_algebra_exists

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Extending the pulled-back geography `G`, the canonical section stack of `g * M`
carries a full rank-`r` algebraic vector bundle total-space package: the algebra of
functions restricted from `V` along `g`, with unit, augmentation and chart isomorphisms,
exhibiting the algebra as the direct image of the structure sheaf. -/
@[blueprint "dm_vector_bundle_pullback_algebra"]
theorem dmVectorBundlePullbackAlgebra
    {K : Type u} [Field K]
    {X X' : StackOver (Spec (CommRingCat.of K))} {r : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (g : StackOver.Hom X' X)
    (M : StackFiniteLocallyFreeModule X.X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r M)
    (G : BundleTotalGeography X'.X hX'.1 r
      (stackFiniteLocallyFree_pullback g.left M)) :
    ∃ W : AlgebraicVectorBundleTotalSpaceZeroSection X'.X hX'.1 r
        (stackFiniteLocallyFree_pullback g.left M),
      W.toBundleTotalGeography = G := by
  obtain ⟨A⟩ := bundleGeometry_functionAlgebraExists G
  obtain ⟨B⟩ := bundleGeometry_augmentationExists A
  exact ⟨{ toBundleTotalGeography := G
           algebra := A.algebra
           evaluate := A.evaluate
           isDirectImage := A.isDirectImage
           unit := A.unit
           unit_evaluate := A.unit_evaluate
           augmentation := B.augmentation
           augmentation_zero := B.augmentation_zero
           augmentation_unit := B.augmentation_unit
           chartAlgebra := B.chartAlgebra }, rfl⟩

end HodgeAtoms.Stack
