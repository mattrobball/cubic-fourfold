module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
public import Mathlib.AlgebraicGeometry.Fiber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Data.Int.Interval

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u


open Classical in
/-- For two finite schemes over `Spec F`, the finrank of the structure
map of their scheme pullback over `Spec F` at the closed point is the
product of the two finranks. Step of
`flatProperAtlasPullbackChartDegree`. -/
@[blueprint "finite_pullback_finrank_mul"]
theorem schemePullbackSndFinrankMul {F : Type u} [Field F]
    {T₁ T₂ : Scheme.{u}} (g₁ : T₁ ⟶ Spec (CommRingCat.of F))
    (g₂ : T₂ ⟶ Spec (CommRingCat.of F)) [IsFinite g₁] [IsFinite g₂] :
    (Limits.pullback.snd g₁ g₂ ≫ g₂).finrank (IsLocalRing.closedPoint F) =
      g₁.finrank (IsLocalRing.closedPoint F) *
        g₂.finrank (IsLocalRing.closedPoint F) := by
  have : Flat g₁ := by infer_instance
  have : Flat g₂ := by infer_instance
  have hconst : ∀ y : T₂, (Limits.pullback.snd g₁ g₂).finrank y =
      g₁.finrank (IsLocalRing.closedPoint F) := by
    intro y
    rw [Scheme.Hom.finrank_pullback_snd]
    congr 1
    exact Subsingleton.elim _ _
  exact Scheme.Hom.finrank_comp _ _ hconst _

end HodgeAtoms.Stack
