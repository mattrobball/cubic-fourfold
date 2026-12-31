module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import StacksFrontier.AlgebraicGeometry.Stacks.AlgebraicStack
public import StacksFrontier.AlgebraicGeometry.Stacks.RepresentableDiagonal
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeProperty
public import StacksFrontier.AlgebraicGeometry.Stacks.SmoothLocalMorphismRelative
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.ChangeOfBigSites
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_ess_surj
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.reflection_site
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.reflection_space_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.reflection_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.reflection_surjective

/-!
# Reflection of a family of site presentations to all schemes

Step of `finite_inertia_slice_quotient_algebraic_smooth_atlas` (Stacks Project, Criteria for
Algebraic Stacks, Theorem Tag 06DC (bootstrap); reflection of a fixed scheme presentation from
every big fppf site to all schemes): a strong transformation `p : h_Ua ⟶ W0` whose restriction
to every big fppf site containing `B0`, `Ua` and the terminal scheme is a representable, smooth and
surjective presentation is representable by algebraic spaces with smooth, and with surjective,
projections read on some etale presentation, on all schemes.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- Reflection of a fixed presentation from all big fppf sites to all schemes: if `p : h_Ua ⟶ W0`
restricts, on every big fppf site containing `B0` and containing the terminal scheme and `Ua`,
to a presentation representable by algebraic spaces, surjective and smooth in the sense of
StacksFrontier, then `p` is representable by algebraic spaces with smooth projections and with
surjective projections, each read on some etale presentation, in the project sense on all
schemes. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection
    (W0 : StackInGroupoids.{u}) (Ua : Scheme.{u})
    (p : (schemeStack Ua).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor)
    (𝒳 : StackOver (⊤_ Scheme.{u})) (h𝒳 : 𝒳.X = W0)
    (pOver : StackOver.Hom (schemeOverStack (Over.mk (Limits.terminal.from Ua))) 𝒳)
    (hlink : HEq pOver.left p) (B0 : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hpres : ∀ (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : B.Contains (⊤_ Scheme.{u})) (hUa : B.Contains Ua)
      (hB0B : Stacks.AlgebraicGeometry.IsContained (τ := Stacks.AlgebraicGeometry.CoveringTopology.fppf) B0 B),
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
              hrep) :
    IsRepresentableWith (HoldsViaSome @Smooth) p ∧
    IsRepresentableWith (HoldsViaSome @Surjective) p := by
  have hgroupF : IsGroupoidValued (schemeStack Ua).toSchPseudofunctor :=
    fun T => (schemeStack Ua).isGroupoid T
  have hgroupG : IsGroupoidValued W0.toSchPseudofunctor :=
    fun T => W0.isGroupoid T
  have key : ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor),
      ∃ R : SpaceRep p t, HoldsViaSome @Smooth R.toBase ∧
        HoldsViaSome @Surjective R.toBase := by
    intro T t
    subst h𝒳
    have ht𝒳 : ∀ (S : Scheme.{u}) (h : S ⟶ T),
        𝒳.str ((t.app (.mk (op S))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨h⟩⟩)) =
          h ≫ Limits.terminal.from T :=
      fun S h => terminalIsTerminal.hom_ext _ _
    obtain ⟨B, hSB, hUaB, hB0B, hT, y, hy, hylink, G, hG, hequiv, hsmG, hsuG⟩ :=
      finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection_site
        _ Ua p 𝒳 rfl pOver hlink B0 hpres T t ht𝒳
    obtain ⟨F, hF, q, π, hπ, hiso⟩ :=
      StacksBridge.exists_spaceRestriction_iso B T hT G hG
    obtain ⟨R, hRspace, hRbase⟩ :=
      finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection_spaceRep
        _ Ua p 𝒳 rfl pOver hlink B0 B hSB hUaB hB0B hpres T hT t t HEq.rfl ht𝒳 y hy hylink G hG hequiv
        F hF q π hπ hiso
    have hsmq : HoldsViaSome @Smooth q :=
      finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection_smooth
        B (⊤_ Scheme.{u}) hSB (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T))
        F hF q π hπ G hG hiso hsmG
    have hsuq : HoldsViaSome @Surjective q :=
      finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection_surjective
        B (⊤_ Scheme.{u}) hSB (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hSB hT (Limits.terminal.from T))
        F hF q π hπ G hG hiso hsuG
    subst hRspace
    refine ⟨R, ?_, ?_⟩
    · rw [eq_of_heq hRbase]; exact hsmq
    · rw [eq_of_heq hRbase]; exact hsuq
  constructor
  · rw [isRepresentableWith_iff]
    refine ⟨hgroupF, hgroupG, fun T t => ?_⟩
    obtain ⟨R, hsm, -⟩ := key T t
    exact ⟨R, hsm⟩
  · rw [isRepresentableWith_iff]
    refine ⟨hgroupF, hgroupG, fun T t => ?_⟩
    obtain ⟨R, -, hsu⟩ := key T t
    exact ⟨R, hsu⟩

end HodgeAtoms.Stack
