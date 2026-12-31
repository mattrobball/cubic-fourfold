module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.stacks_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.reflection

/-!
# A flat, surjective atlas from a scheme yields a smooth atlas

Step of `finite_inertia_slice_quotient_algebraic` (Stacks Project, Criteria for Algebraic
Stacks, Theorem Tag 06DC (bootstrap)): a stack in groupoids with a morphism from the stack of
a scheme that is representable by algebraic spaces, flat and locally of finite presentation
and surjective on some etale presentation has a smooth atlas.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- A stack in groupoids `W0` admitting a morphism `a0 : h_U' ⟶ W0` from the stack of a scheme
that is representable by algebraic spaces, flat and locally of finite presentation and surjective
on some etale presentation, has a smooth atlas (Stacks Project, Tag 06DC). -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas (U' : Scheme.{u})
    (W0 : StackInGroupoids.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U') W0)
    (ha0 : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) a0)
    (ha0surj : IsRepresentableWith (HoldsViaSome @Surjective) a0) :
    Nonempty (SmoothAtlas W0.toSchPseudofunctor) := by
  obtain ⟨B0, hS0, 𝒳, h𝒳, hU', hAlg⟩ :=
    finiteInertia_sliceQuotientAlgebraic_smoothAtlas_stacksAlgebraic U' W0 a0 ha0 ha0surj
  obtain ⟨Ua, p, pOver, hlink, _hUaB0, hpres⟩ :=
    finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentation U' W0 a0 ha0 ha0surj
      B0 hS0 𝒳 h𝒳 hU' hAlg
  obtain ⟨hsm, hsurj⟩ :=
    finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection W0 Ua p 𝒳 h𝒳 pOver hlink B0 hpres
  exact ⟨{ U := Ua, map := p, isSmooth := hsm, isSurjective := hsurj }⟩

end HodgeAtoms.Stack
