module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.stacks_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import StacksFrontier.AlgebraicGeometry.Stacks.AlgebraicStack
public import StacksFrontier.AlgebraicGeometry.Stacks.RepresentableDiagonal
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeProperty
public import StacksFrontier.AlgebraicGeometry.Stacks.SmoothLocalMorphismRelative
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.ChangeOfBigSites
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartSmallerBase
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.presentation_transport_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.presentation_transport_point
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.presentation_transport_comparison_b0
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.presentation_transport_descent_b
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.presentation_transport_b0_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.reflection_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.reflection_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.presentation_transport_small_self_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.stacks_algebraic_atlas_in_site
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import StacksFrontier.AlgebraicGeometry.Spaces.RelationSize
import StacksFrontier.AlgebraicGeometry.Size.Cutoff

/-!
# Transport of a fixed presentation to larger big fppf sites

Step of `finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation`: a morphism `pOver`
from the stack of a scheme `Ua` which restricts to a representable, surjective and smooth
presentation on a fixed big fppf site `B0` still does so on every larger big fppf site containing
`B0`, the terminal scheme and `Ua`. The flat, surjective presentation `a0` from the scheme `U'`
in `B0` is the auxiliary cover along which representability, smoothness and surjectivity descend
from the fixed site: the 2-fibre product of `pOver` with a point over any test scheme is the
fibre product of the corresponding 2-fibre products with `a0`, and smoothness and surjectivity
of a morphism of algebraic spaces can be checked after pullback along the flat surjective cover
representing `a0` over that test scheme.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Transport of the presentation from the fixed site `B0` to any larger big fppf site `B`
containing `B0` (in the sense of `AlgebraicGeometry.IsContained`), the terminal scheme and `Ua`:
if the restriction of `pOver` to `B0` is representable by algebraic spaces, surjective and smooth
on representing algebraic spaces, then so is its restriction to `B`. The auxiliary morphism
`a0` is representable by algebraic spaces that are flat and locally of finite presentation on
some etale presentation and surjective on some etale presentation. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentation_transport
    (U' : Scheme.{u}) (W0 : StackInGroupoids.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U') W0)
    (ha0 : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) a0)
    (ha0surj : IsRepresentableWith (HoldsViaSome @Surjective) a0)
    (B0 : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS0 : B0.Contains (⊤_ Scheme.{u}))
    (𝒳 : StackOver (⊤_ Scheme.{u})) (h𝒳 : 𝒳.X = W0) (hU' : B0.Contains U')
    (Ua : Scheme.{u}) (hUa0 : B0.Contains Ua)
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
  subst h𝒳
  obtain ⟨R, R0, hRflat, _hRsurj, hR0flat, _hR0surj⟩ :=
    finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentation_transport_comparison
      U' 𝒳.X a0 ha0 ha0surj Ua pOver.left
  have ha𝒳 : ∀ (S : Scheme.{u}) (h : S ⟶ U'),
      𝒳.str ((a0.app (.mk (op S))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ U')) from ⟨⟨h⟩⟩)) =
        h ≫ Limits.terminal.from U' :=
    fun _ _ => terminal.hom_ext _ _
  obtain ⟨y, hy, hylink, F0, hF0, eq0, hsmooth0, hsurj0⟩ :=
    finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentation_transport_point
      U' Ua B0 hS0 hU' 𝒳 a0 ha𝒳 pOver hrep0
  have ht𝒳 : ∀ (S : Scheme.{u}) (h : S ⟶ Ua),
      𝒳.str ((pOver.left.app (.mk (op S))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ Ua)) from ⟨⟨h⟩⟩)) =
        h ≫ Limits.terminal.from Ua :=
    fun _ _ => terminal.hom_ext _ _
  -- A `B0`-small presentation of `R0` is the isolated size lemma; an arbitrary
  -- presentation of `R0` need not lie in `B0`. Along it, `R` is shrunk into `B0` by
  -- `stacksAlgebraic_atlasInSite`, with the same cutoff bound as in `descent_b`.
  obtain ⟨π0, hπ0⟩ :=
    finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentation_transport_smallSelfAtlas
      U' Ua B0 hS0 hU' hUa0 𝒳 a0 ha0 ha0surj pOver hrep0 R0 hR0flat
  have hlfpR0 : HoldsViaSome @LocallyOfFinitePresentation R0.toBase := by
    obtain ⟨π₀, hπ₀⟩ := hR0flat
    exact ⟨π₀, hπ₀.2⟩
  have hlfpchart0 : LocallyOfFinitePresentation (yoneda.preimage (π0.a ≫ R0.toBase)) :=
    (holdsViaSome_iff_holdsViaEvery
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) R0.isAlgebraicSpace R0.toBase).1 hlfpR0 π0
  obtain ⟨πR, hπR⟩ :=
    finiteInertia_sliceQuotientAlgebraic_smoothAtlas_stacksAlgebraic_atlasInSite
      U' 𝒳.X a0 R0 π0 B0 Ua hUa0 pOver.left R hRflat (by
        have hmax : max (Stacks.AlgebraicGeometry.Scheme.size Ua) (max (Stacks.AlgebraicGeometry.Scheme.size U') (Stacks.AlgebraicGeometry.Scheme.size π0.U)) < B0.cutoff :=
          max_lt hUa0 (max_lt hU' hπ0)
        exact B0.cutoff_isStrongPrelimit
          (B0.cutoff_isStrongPrelimit (B0.cutoff_isStrongPrelimit hmax)))
  have hlfpR : HoldsViaSome @LocallyOfFinitePresentation R.toBase := by
    obtain ⟨π₀, hπ₀⟩ := hRflat
    exact ⟨π₀, hπ₀.2⟩
  have hlfpchartR : LocallyOfFinitePresentation (yoneda.preimage (πR.a ≫ R.toBase)) :=
    (holdsViaSome_iff_holdsViaEvery
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) R.isAlgebraicSpace R.toBase).1 hlfpR πR
  -- The self-fibre product of the chart of `R` lies in `B0`: it maps monomorphically
  -- to `πR.U ×_Ua πR.U`, which lies in `B0` since `πR.U` does.
  have hπRR : B0.Contains (πR.isEtaleAtlas.etale.rep.pullback πR.a) := by
    set rep := πR.isEtaleAtlas.etale.rep with hrepdef
    set chart : πR.U ⟶ Ua := yonedaEquiv (πR.a ≫ R.toBase) with hchartdef
    have hchart : yoneda.map chart = πR.a ≫ R.toBase :=
      yonedaEquiv.injective (by rw [yonedaEquiv_yoneda_map])
    have hw : rep.fst' πR.a ≫ chart = rep.snd πR.a ≫ chart := by
      apply yoneda.map_injective
      rw [Functor.map_comp, Functor.map_comp, hchart, rep.map_fst' πR.a]
      have h := congrArg (· ≫ R.toBase) (rep.isPullback' πR.a).w
      rw [rep.map_fst' πR.a] at h
      simpa only [Category.assoc] using h
    let m : rep.pullback πR.a ⟶ pullback chart chart :=
      pullback.lift (rep.fst' πR.a) (rep.snd πR.a) hw
    have hm : Mono m := ⟨fun {Z} k k' hk => by
      have e₁ : k ≫ rep.fst' πR.a = k' ≫ rep.fst' πR.a := by
        simpa [m] using congrArg (· ≫ pullback.fst chart chart) hk
      have e₂ : k ≫ rep.snd πR.a = k' ≫ rep.snd πR.a := by
        simpa [m] using congrArg (· ≫ pullback.snd chart chart) hk
      exact rep.hom_ext' e₁ e₂⟩
    haveI : Mono m := hm
    exact Stacks.AlgebraicGeometry.BigFppfSite.contains_of_mono B0 m
      (Stacks.AlgebraicGeometry.Scheme.size_pullback_lt chart chart hπR hπR)
  obtain ⟨_GR, _hGR, _hlfpGR, ⟨_isoR⟩, hcompR⟩ :=
    finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentation_transport_comparisonB0
      U' Ua Ua B0 hS0 hU' hUa0 hUa0 𝒳 a0 ha0 ha0surj a0 ha𝒳 pOver pOver.left ht𝒳 R hRflat
      πR hπR hπRR hlfpchartR y hy hylink F0 hF0 eq0 hsmooth0 hsurj0
  -- For `R` the compatibility data are the identity ones: `t = pOver.left`,
  -- `eT = 𝟙`, `a𝒳 = a0`, and `αt` is the canonical unitor comparison.
  obtain ⟨isoR'⟩ := hcompR (Iso.refl Ua)
    (@Iso.refl _ Pseudofunctor.StrongTrans.homCategory a0) (@Iso.refl _ _ _)
  have hsmoothR : HoldsViaSome @Smooth R.toSource :=
    finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection_smooth
      B0 (⊤_ Scheme.{u}) hS0
      (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U'))
      R.space R.isAlgebraicSpace R.toSource πR hπR F0 hF0 ⟨isoR'.symm⟩ hsmooth0
  have hsurjR : HoldsViaSome @Surjective R.toSource :=
    finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection_surjective
      B0 (⊤_ Scheme.{u}) hS0
      (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U'))
      R.space R.isAlgebraicSpace R.toSource πR hπR F0 hF0 ⟨isoR'.symm⟩ hsurj0
  exact finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentation_transport_descentB
    U' Ua B0 hS0 hU' hUa0 𝒳 a0 ha0 ha0surj pOver hrep0 R R0
    πR hπR hlfpchartR π0 hπ0 hlfpchart0 hsmoothR hsurjR B hSB hUa hB0B

end HodgeAtoms.Stack
