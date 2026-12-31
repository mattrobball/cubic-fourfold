module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_points

/-!
# A stack with a flat, surjective atlas from a scheme is algebraic

Step of `finite_inertia_slice_quotient` (Stacks Project, Criteria for Algebraic Stacks,
Theorem Tag 06DC (bootstrap), and Tags 04XE and 04XF for points): a stack in groupoids with a
morphism from the stack of a scheme that is representable by algebraic spaces, flat and locally
of finite presentation and surjective on some etale presentation is an algebraic stack, and the
induced map on point spaces is surjective.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- A stack in groupoids `W0` admitting a morphism `a0 : h_U' ⟶ W0` from the stack of a scheme
that is representable by algebraic spaces, flat and locally of finite presentation and surjective
on some etale presentation, is an algebraic stack (Stacks Project, Tag 06DC), and the induced
map on point spaces from `a0` is surjective (Stacks Project, Tags 04XE and 04XF). -/
@[blueprint "finite_inertia_slice_quotient_algebraic"]
theorem finiteInertia_sliceQuotientAlgebraic (U' : Scheme.{u})
    (W0 : StackInGroupoids.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U') W0)
    (ha0 : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) a0)
    (ha0surj : IsRepresentableWith (HoldsViaSome @Surjective) a0) :
    IsAlgebraicStack W0 ∧
      (∀ y : dmFiniteTypeProperStacks.points W0,
        y ∈ Set.range (Classical.choose (stackPoints_map_continuous a0))) := by
  obtain ⟨V⟩ := finiteInertia_sliceQuotientAlgebraic_smoothAtlas U' W0 a0 ha0 ha0surj
  exact ⟨SmoothAtlas.isAlgebraicStack W0 V,
    finiteInertia_sliceQuotientAlgebraic_points U' W0 a0 ha0surj⟩

end HodgeAtoms.Stack
