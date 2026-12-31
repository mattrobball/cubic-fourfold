module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import StacksFrontier.AlgebraicGeometry.Stacks.AlgebraicStack
public import StacksFrontier.AlgebraicGeometry.Stacks.RepresentableDiagonal
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeProperty
public import StacksFrontier.AlgebraicGeometry.Stacks.SmoothLocalMorphismRelative
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.ChangeOfBigSites
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.presentation_transport_comparison_b0
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.presentation_transport_descent_b_cover_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.presentation_transport_descent_b_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.stacks_algebraic_atlas_in_site

/-!
# Descent of the presentation from `B0` to a larger big fppf site `B`

Step of
`finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport`: given the
representing spaces `R` (for `a0 x pOver.left`) and `R0` (for `a0 x a0`) with etale
presentations by schemes of `B0` whose composites to `Ua` resp. `U'` are locally of
finite presentation, and with the projection of `R` to `U'` smooth and surjective on some
etale presentation, the restriction of `pOver` to every larger big fppf site `B`
containing `B0`, the terminal scheme and `Ua` is representable by algebraic spaces,
surjective and smooth on representing algebraic spaces. No smoothness of the projection
of `R0` to `U'` is assumed or needed.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- Descent to a larger big fppf site `B`: from `B0`-presentations of the representing
spaces `R` (for `a0 x pOver.left`) and `R0` (for `a0 x a0`) with locally finitely
presented composites, and a smooth, surjective projection of `R` to `U'` on some etale
presentation, the restriction of `pOver` to `B` is representable by algebraic spaces,
surjective and smooth on representing algebraic spaces. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_descent_b"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentation_transport_descentB
    (U' Ua : Scheme.{u})
    (B0 : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS0 : B0.Contains (⊤_ Scheme.{u})) (hU' : B0.Contains U')
    (hUa0 : B0.Contains Ua)
    (𝒳 : StackOver (⊤_ Scheme.{u}))
    (a0 : StackInGroupoids.Hom (schemeStack U') 𝒳.X)
    (ha0 : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) a0)
    (ha0surj : IsRepresentableWith (HoldsViaSome @Surjective) a0)
    (pOver : StackOver.Hom
      (schemeOverStack (Over.mk (Limits.terminal.from Ua))) 𝒳)
    (hrep0 : ∃ (hrep : Stacks.AlgebraicGeometry.Stack.IsRepresentableByAlgebraicSpaces
        B0 (⊤_ Scheme.{u}) hS0
        (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver).hom),
      Stacks.AlgebraicGeometry.Stack.HasRelativeProperty.{u, u, u + 1, u}
          B0 (⊤_ Scheme.{u}) hS0
          (Stacks.AlgebraicGeometry.Space.surjectiveMorphismProperty B0 (⊤_ Scheme.{u}) hS0)
          (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver)
          hrep ∧
      Stacks.AlgebraicGeometry.Stack.HasRelativeProperty.{u, u, u + 1, u}
          B0 (⊤_ Scheme.{u}) hS0
          (Stacks.AlgebraicGeometry.Space.smoothMorphismProperty B0 (⊤_ Scheme.{u}) hS0)
          (StacksBridge.toCatFiberedInGroupoidsMap B0 (⊤_ Scheme.{u}) hS0 pOver)
          hrep)
    (R : SpaceRep a0 pOver.left) (R0 : SpaceRep a0 a0)
    (πR : EtalePresentation R.space) (hπR : B0.Contains πR.U)
    (hlfpR : LocallyOfFinitePresentation (yoneda.preimage (πR.a ≫ R.toBase)))
    (π0 : EtalePresentation R0.space) (hπ0 : B0.Contains π0.U)
    (hlfp0 : LocallyOfFinitePresentation (yoneda.preimage (π0.a ≫ R0.toBase)))
    (hsmoothR : HoldsViaSome @Smooth R.toSource)
    (hsurjR : HoldsViaSome @Surjective R.toSource)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : B.Contains (⊤_ Scheme.{u})) (hUa : B.Contains Ua)
    (hB0B : Stacks.AlgebraicGeometry.IsContained (τ := Stacks.AlgebraicGeometry.CoveringTopology.fppf) B0 B) :
    ∃ (hrep : Stacks.AlgebraicGeometry.Stack.IsRepresentableByAlgebraicSpaces
        B (⊤_ Scheme.{u}) hSB
        (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver).hom),
      Stacks.AlgebraicGeometry.Stack.HasRelativeProperty.{u, u, u + 1, u}
          B (⊤_ Scheme.{u}) hSB
          (Stacks.AlgebraicGeometry.Space.surjectiveMorphismProperty B (⊤_ Scheme.{u}) hSB)
          (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)
          hrep ∧
      Stacks.AlgebraicGeometry.Stack.HasRelativeProperty.{u, u, u + 1, u}
          B (⊤_ Scheme.{u}) hSB
          (Stacks.AlgebraicGeometry.Space.smoothMorphismProperty B (⊤_ Scheme.{u}) hSB)
          (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)
          hrep := by
  classical
  have hπ0B : B.Contains π0.U := Stacks.AlgebraicGeometry.largerContains hB0B hπ0
  have hU'B : B.Contains U' := Stacks.AlgebraicGeometry.largerContains hB0B hU'
  refine finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentationTransportDescentB_descent
    U' Ua B0 hU' 𝒳 a0 ha0 ha0surj pOver R πR hπR B hSB hUa hB0B ?_
  intro V hV τ C hCflat hCsurj
  obtain ⟨πC, hπC⟩ :=
    finiteInertia_sliceQuotientAlgebraic_smoothAtlas_stacksAlgebraic_atlasInSite
      U' 𝒳.X a0 R0 π0 B V hV τ C hCflat (by
        have hmax : max (Stacks.AlgebraicGeometry.Scheme.size V) (max (Stacks.AlgebraicGeometry.Scheme.size U') (Stacks.AlgebraicGeometry.Scheme.size π0.U)) < B.cutoff :=
          max_lt hV (max_lt hU'B hπ0B)
        exact B.cutoff_isStrongPrelimit
          (B.cutoff_isStrongPrelimit (B.cutoff_isStrongPrelimit hmax)))
  obtain ⟨_hWalg, hsmoothW, hsurjW⟩ :=
    finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentationTransportDescentB_coverPullback
      U' Ua V 𝒳 a0 pOver R τ C hsmoothR hsurjR πC
  exact ⟨πC, hπC, hsmoothW, hsurjW⟩

end HodgeAtoms.Stack
