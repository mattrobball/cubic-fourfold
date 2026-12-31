module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.presentation_transport_reflection_lfp
public import StacksFrontier.AlgebraicGeometry.Spaces.FinitePresentation
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartSmallerBase
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.ChangeOfBigSites
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_ess_surj
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_full
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.presentation_transport_isomorphism_lfp_restriction
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartLocality
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleCharts
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.FinitePresentationLocalAtSource

/-!
# A small presentation from algebraicity and local finite presentation on `B0`

Step of
`finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport`: an algebraic
space `P` over `Ua` whose restriction to `B0` is algebraic and locally of finite presentation,
and which is locally of finite presentation on some etale presentation on all schemes, has an
etale presentation by a scheme of `B0` whose composite with the projection is locally of
finite presentation. The model of the restriction over `Ua` supplied by
`exists_spaceRestriction_iso` has a small chart reflecting local finite presentation, and the
lift of the restricted isomorphism to all schemes is an isomorphism by the one-sided
restriction-detection lemma.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A `B0`-small locally finitely presented presentation from algebraicity and local finite
presentation on `B0`: if the restriction of `P` to `B0` over `Ua` is an algebraic space
locally of finite presentation over `Ua`, and `P -> h_Ua` is locally of finite presentation on
some etale presentation, then `P` has an etale presentation by a scheme of `B0` whose
composite with `P -> h_Ua` is locally of finite presentation. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_b0_presentation"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentation_transport_b0Presentation
    (Ua : Scheme.{u}) (P : SchemePresheaf.{u}) (p : P ⟶ yoneda.obj Ua)
    (hP : Spaces.IsAlgebraicSpace P)
    (B0 : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hUa0 : B0.Contains Ua)
    (hG0 : Stacks.AlgebraicGeometry.IsAlgebraicSpace B0 Ua hUa0
      (StacksBridge.spaceRestriction B0 Ua hUa0 P p).toFunctor)
    (hlfpG0 : Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B0 Ua hUa0
      (Stacks.AlgebraicGeometry.Space.toYonedaId B0 Ua hUa0
        (StacksBridge.spaceRestriction B0 Ua hUa0 P p).toFunctor))
    (hlfpP : HoldsViaSome @LocallyOfFinitePresentation p) :
    ∃ π : EtalePresentation P, B0.Contains π.U ∧
      LocallyOfFinitePresentation (yoneda.preimage (π.a ≫ p)) := by
  -- The global model of the `B0`-restriction, with a small presentation.
  obtain ⟨Ft, hFt, qFt, πFt, hπFt, ⟨e⟩⟩ :=
    StacksBridge.exists_spaceRestriction_iso B0 Ua hUa0
      (StacksBridge.spaceRestriction B0 Ua hUa0 P p).toFunctor hG0
  -- Lift the isomorphism of restrictions to a morphism over `Ua` on all schemes.
  obtain ⟨Φ, ⟨hΦeq, hagree⟩, -⟩ :=
    StacksBridge.existsUnique_hom_of_spaceRestriction B0 Ua hUa0 hFt.isSheaf hP.isSheaf qFt p
      πFt hπFt e.hom
  -- Local finite presentation of the model on its small chart, reflected from `B0`.
  have hlfpFt : HoldsViaSome @LocallyOfFinitePresentation qFt :=
    finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentation_transport_reflectionLfp
      B0 Ua hUa0 Ft hFt qFt πFt hπFt
      (StacksBridge.spaceRestriction B0 Ua hUa0 P p).toFunctor hG0 ⟨e⟩ hlfpG0
  have hlfpchart : LocallyOfFinitePresentation (yoneda.preimage (πFt.a ≫ qFt)) :=
    (holdsViaSome_iff_holdsViaEvery
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hFt qFt).1 hlfpFt πFt
  -- `Φ` is bijective on sections of the restrictions to `B0`.
  have hbij : ∀ W : Stacks.AlgebraicGeometry.BigFppfOver B0 Ua hUa0,
      Function.Bijective (fun s : (StacksBridge.spaceRestriction B0 Ua hUa0 Ft qFt).toFunctor.obj (op W) =>
        (⟨Φ.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B0 Ua hUa0).obj W)) s.1, by
          rw [StacksBridge.mem_spaceRestriction_iff]
          have h1 := ConcreteCategory.congr_hom
            (NatTrans.congr_app hΦeq (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B0 Ua hUa0).obj W))) s.1
          exact h1.trans ((StacksBridge.mem_spaceRestriction_iff B0 Ua hUa0 Ft qFt (op W) s.1).1 s.2)⟩ :
          (StacksBridge.spaceRestriction B0 Ua hUa0 P p).toFunctor.obj (op W))) := by
    intro W
    have hbij_e : Function.Bijective (e.hom.app (op W)) :=
      (CategoryTheory.isIso_iff_bijective _).mp inferInstance
    constructor
    · intro s₁ s₂ hs
      have h1 : Φ.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B0 Ua hUa0).obj W)) s₁.1 =
          Φ.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B0 Ua hUa0).obj W)) s₂.1 :=
        congrArg Subtype.val hs
      have h2 : e.hom.app (op W) s₁ = e.hom.app (op W) s₂ :=
        Subtype.ext ((hagree (op W) s₁).trans (h1.trans (hagree (op W) s₂).symm))
      exact hbij_e.1 h2
    · intro t
      obtain ⟨s, hs⟩ := hbij_e.2 t
      exact ⟨s, Subtype.ext ((hagree (op W) s).symm.trans (congrArg Subtype.val hs))⟩
  -- An arbitrary presentation of `P`, for the one-sided lemma.
  obtain ⟨UP, aP, haP⟩ := hP.exists_etaleAtlas
  let πP : EtalePresentation P := ⟨UP, aP, haP⟩
  -- On every enlargement containing the scheme of `πP`, the restriction of `P` is algebraic
  -- and locally of finite presentation over `Ua`.
  have hP_site : ∀ (B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hT' : B'.Contains Ua),
      Stacks.AlgebraicGeometry.IsContained (τ := Stacks.AlgebraicGeometry.CoveringTopology.fppf) B0 B' → B'.Contains πP.U →
      Stacks.AlgebraicGeometry.IsAlgebraicSpace B' Ua hT'
        (StacksBridge.spaceRestriction B' Ua hT' P p).toFunctor ∧
      Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B' Ua hT'
        (Stacks.AlgebraicGeometry.Space.toYonedaId B' Ua hT'
          (StacksBridge.spaceRestriction B' Ua hT' P p).toFunctor) := by
    intro B' hT' _hcont hπP'
    have hG' : Stacks.AlgebraicGeometry.IsAlgebraicSpace B' Ua hT'
        (StacksBridge.spaceRestriction B' Ua hT' P p).toFunctor :=
      StacksBridge.isAlgebraicSpace_spaceRestriction B' Ua hT' P hP p πP hπP'
    refine ⟨hG', ?_⟩
    have hresp : MorphismProperty.RespectsIso
        (@LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u}) :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    have hpre : yoneda.preimage (πP.a ≫ p) = yonedaEquiv (πP.a ≫ p) := by
      rw [← yonedaEquiv_yoneda_map (yoneda.preimage (πP.a ≫ p)), Functor.map_preimage]
    have hchartP : LocallyOfFinitePresentation (yoneda.preimage (πP.a ≫ p)) :=
      (holdsViaSome_iff_holdsViaEvery
        (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hP p).1 hlfpP πP
    obtain ⟨V, x, eC, he, key⟩ :=
      StacksBridge.exists_chart_spaceRestriction B' Ua hT' P p πP hπP'
    have haEtale := key _ πP.isEtaleAtlas.etale
    have haSurj := key _ πP.isEtaleAtlas.surjective
    let termObj : Stacks.AlgebraicGeometry.BigFppfOver B' Ua hT' := Over.mk (𝟙 (B'.obj hT'))
    have hbEtale := Stacks.AlgebraicGeometry.Space.presheaf_etale_id B' Ua hT' termObj
    let hV : V ⟶ termObj := Over.homMk V.hom (by simp [termObj])
    have hterm : Limits.IsTerminal (yoneda.obj termObj) :=
      (Over.mkIdTerminal (X := B'.obj hT')).isTerminalObj yoneda _
    have hcomm : yoneda.map hV ≫ 𝟙 (yoneda.obj termObj) =
        yonedaEquiv.symm x ≫
          Stacks.AlgebraicGeometry.Space.toYonedaId B' Ua hT'
            (StacksBridge.spaceRestriction B' Ua hT' P p).toFunctor :=
      hterm.hom_ext _ _
    have hmap : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' Ua hT').map hV = B'.inclusion.map V.hom := rfl
    have hlocmap : LocallyOfFinitePresentation ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' Ua hT').map hV) ↔
        LocallyOfFinitePresentation (yoneda.preimage (πP.a ≫ p)) := by
      rw [hmap, ← he, hpre]
      exact MorphismProperty.cancel_left_of_respectsIso _ eC.hom _
    refine (Stacks.AlgebraicGeometry.Space.holdsOnEveryEtaleChart_iff_surjectiveChart B' Ua hT'
      (@LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u})
      Stacks.AlgebraicGeometry.LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget hG'
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B' Ua hT' termObj) _).mpr ?_
    exact ⟨V, termObj, yonedaEquiv.symm x, 𝟙 (yoneda.obj termObj), hV, haEtale, hbEtale,
      haSurj, hcomm, hlocmap.2 hchartP⟩
  -- Hence `Φ` is an isomorphism on all schemes.
  have hΦiso : IsIso Φ :=
    finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentation_transport_isomorphismLfpRestriction
      Ua Ft P qFt p hFt hP πFt hlfpchart B0 hUa0 hπFt πP Φ hΦeq hbij hP_site
  haveI : IsIso Φ := hΦiso
  refine ⟨⟨πFt.U, πFt.a ≫ Φ, πFt.isEtaleAtlas.comp_iso (asIso Φ)⟩, hπFt, ?_⟩
  show LocallyOfFinitePresentation (yoneda.preimage ((πFt.a ≫ Φ) ≫ p))
  rw [Category.assoc, hΦeq]
  exact hlfpchart

end HodgeAtoms.Stack
