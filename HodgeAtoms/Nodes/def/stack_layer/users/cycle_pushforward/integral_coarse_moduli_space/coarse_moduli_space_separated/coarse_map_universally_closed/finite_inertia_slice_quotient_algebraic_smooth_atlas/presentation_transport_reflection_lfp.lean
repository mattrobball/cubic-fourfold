module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeProperty
public import StacksFrontier.AlgebraicGeometry.Spaces.FinitePresentation
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartSmallerBase
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_lfp
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartArrowIso
import StacksFrontier.AlgebraicGeometry.Artin.ContractionSolutionCurveFamilyBase
import StacksFrontier.AlgebraicGeometry.Spaces.SmoothMorphismProperty
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.SchemeTheoreticImageSiteOpen
import StacksFrontier.AlgebraicGeometry.Spaces.SmoothOverField
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleModulePullbackEpiLocal

/-!
# Local finite presentation reflection for a restricted algebraic space

Step of
`finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport`: if the
restriction to a big fppf site of a TauCeti algebraic space `F` over a scheme `T` is isomorphic
to an algebraic space `G` over `T` on that site whose structural morphism to `T` is locally of
finite presentation, and `F` has an etale presentation by a scheme of the site, then the
projection `F -> h_T` is locally of finite presentation read on some etale presentation.
This is the reverse direction of
`finite_inertia_slice_quotient_algebraic_smooth_atlas_stacks_algebraic_flat_lfp_restriction`,
adapted from `..._reflection_smooth`.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Reverse local finite presentation for spaces: local finite presentation of the structural
morphism of a representing algebraic space on a big fppf site reflects to local finite
presentation of the projection of the extended TauCeti algebraic space, read on some etale
presentation. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_reflection_lfp"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentation_transport_reflectionLfp
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (T : Scheme.{u}) (hT : B.Contains T)
    (F : SchemePresheaf.{u}) (hF : Spaces.IsAlgebraicSpace F)
    (q : F ⟶ yoneda.obj T) (π : EtalePresentation F) (hπ : B.Contains π.U)
    (G : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ ⥤ Type u)
    (hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T hT G)
    (hiso : Nonempty ((StacksBridge.spaceRestriction B T hT F q).toFunctor ≅ G))
    (hlfpG : Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B T hT
      (Stacks.AlgebraicGeometry.Space.toYonedaId B T hT G)) :
    HoldsViaSome @LocallyOfFinitePresentation q := by
  obtain ⟨α⟩ := hiso
  have hG_alg : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T hT
      (StacksBridge.spaceRestriction B T hT F q).toFunctor :=
    StacksBridge.isAlgebraicSpace_spaceRestriction B T hT F hF q π hπ
  have htoR : α.hom ≫ Stacks.AlgebraicGeometry.Space.toYonedaId B T hT G =
      Stacks.AlgebraicGeometry.Space.toYonedaId B T hT
        (StacksBridge.spaceRestriction B T hT F q).toFunctor := by
    rw [Stacks.AlgebraicGeometry.Space.toYonedaId_eq_terminal_from_comp, Stacks.AlgebraicGeometry.Space.toYonedaId_eq_terminal_from_comp]
    rw [← Category.assoc]
    congr 1
    exact terminal.hom_ext _ _
  have hlfpRestr : Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B T hT
      (Stacks.AlgebraicGeometry.Space.toYonedaId B T hT
        (StacksBridge.spaceRestriction B T hT F q).toFunctor) :=
    (Stacks.AlgebraicGeometry.Space.holdsOnEveryEtaleChart_iff_of_comm_iso B T hT
      (@LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u})
      (Stacks.AlgebraicGeometry.Space.toYonedaId B T hT
        (StacksBridge.spaceRestriction B T hT F q).toFunctor)
      (Stacks.AlgebraicGeometry.Space.toYonedaId B T hT G)
      α (Iso.refl _) (by simpa using htoR)).mpr hlfpG
  have hπlfp : LocallyOfFinitePresentation (yoneda.preimage (π.a ≫ q)) :=
    (StacksBridge.isLocallyOfFinitePresentation_spaceRestriction_iff
      B T hT F q π hπ hG_alg).1 hlfpRestr
  exact (holdsViaSome_iff_exists q).2 ⟨π, hπlfp⟩

end HodgeAtoms.Stack
