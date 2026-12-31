module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeProperty
public import StacksFrontier.AlgebraicGeometry.Spaces.Flat
public import StacksFrontier.AlgebraicGeometry.Spaces.FinitePresentation
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import StacksFrontier.AlgebraicGeometry.Stacks.FiniteHilbert.LciLocusSurjective
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.Flat
import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveOnPoints
import StacksFrontier.AlgebraicGeometry.Spaces.ClosedImmersionQC
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.FlatLocalAtSource
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.FinitePresentationLocalAtSource

/-!
# Flatness and local finite presentation descend to the restriction to a big site

Step of `finite_inertia_slice_quotient_algebraic_smooth_atlas_stacks_algebraic` (Stacks Project,
Criteria for Algebraic Stacks, Theorem Tag 06DC (bootstrap)): the restriction to a big fppf site
of a TauCeti algebraic space whose projection is flat and locally of finite presentation on some
etale presentation is flat and locally of finite presentation as a morphism of algebraic spaces,
when the presentation lies in the site. This is the flat and locally finitely presented analogue
of `def.stack_layer.stacks_bridge.space_restriction_smooth`.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Let `F` be a TauCeti algebraic space over the scheme of an object `U` of the big fppf site of
`S` (through `q : F ⟶ h_U`) whose projection `q` is flat and locally of finite presentation (read
on some etale presentation), and with an etale presentation `π` whose scheme lies in `B`. If the
restriction of `F` to the big fppf site of `U` is an algebraic space, its structure map to `U`,
read as a morphism of algebraic spaces over `S`, is flat and locally of finite presentation. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_stacks_algebraic_flat_lfp_restriction"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_stacksAlgebraic_flatLfpRestriction
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (F : SchemePresheaf.{u})
    (hF : Spaces.IsAlgebraicSpace F) (q : F ⟶ yoneda.obj U.left.obj)
    (hq : HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation) q)
    (π : EtalePresentation F) (hπ : B.Contains π.U)
    (hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B U.left.obj U.left.property
      (StacksBridge.spaceRestriction B U.left.obj U.left.property F q).toFunctor) :
    Stacks.AlgebraicGeometry.Space.IsFlat B S hS (Stacks.AlgebraicGeometry.algebraicSpaceMap B S hS U
      ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B U.left.obj S U.left.property hS U.hom).obj ⟨_, hG⟩)).hom ∧
    Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B S hS (Stacks.AlgebraicGeometry.algebraicSpaceMap B S hS U
      ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B U.left.obj S U.left.property hS U.hom).obj ⟨_, hG⟩)).hom := by
  obtain ⟨V, x, e, he, key⟩ :=
    StacksBridge.exists_chart_spaceRestriction B U.left.obj U.left.property F q π hπ
  have hyon : ∀ {X Y : Scheme.{u}} (f : yoneda.obj X ⟶ yoneda.obj Y),
      yoneda.preimage f = yonedaEquiv f := by
    intro X Y f
    rw [← yonedaEquiv_yoneda_map (yoneda.preimage f), Functor.map_preimage]
  have hqFlat : HoldsViaSome (@Flat.{u}) q := by
    obtain ⟨π₀, hπ₀⟩ := hq
    exact ⟨π₀, hπ₀.1⟩
  have hqLfp : HoldsViaSome (@LocallyOfFinitePresentation.{u}) q := by
    obtain ⟨π₀, hπ₀⟩ := hq
    exact ⟨π₀, hπ₀.2⟩
  have hflatU : Flat (yonedaEquiv (π.a ≫ q)) := by
    rw [← hyon]
    exact (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inr (Or.inl rfl))) hF q).1 hqFlat π
  have hlfpU : LocallyOfFinitePresentation (yonedaEquiv (π.a ≫ q)) := by
    rw [← hyon]
    exact (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hF q).1
      hqLfp π
  have hVFlat : Flat (B.inclusion.map V.hom) := by
    rw [← he]
    have := hflatU
    infer_instance
  have hVlfp : LocallyOfFinitePresentation (B.inclusion.map V.hom) := by
    rw [← he]
    have := hlfpU
    infer_instance
  have hsurj : Stacks.AlgebraicGeometry.Space.IsSurjective B U.left.obj U.left.property (yonedaEquiv.symm x) :=
    Stacks.AlgebraicGeometry.Space.isSurjective_of_presheafSurjective B U.left.obj U.left.property _
      (key _ π.isEtaleAtlas.surjective)
  have hetale : Stacks.AlgebraicGeometry.Space.IsEtale B U.left.obj U.left.property (yonedaEquiv.symm x) :=
    Stacks.AlgebraicGeometry.Space.isEtale_of_presheaf_etale B U.left.obj U.left.property
      (key _ π.isEtaleAtlas.etale)
  have gen : ∀ (P : MorphismProperty Scheme.{u}),
      Stacks.AlgebraicGeometry.IsEtaleLocalOnSourceAndTarget P → P.IsStableUnderComposition →
      P.IsStableUnderBaseChange →
      (∀ {Z W : Scheme.{u}} (g : Z ⟶ W), Etale g → P g) →
      P (B.inclusion.map V.hom) →
      Stacks.AlgebraicGeometry.Space.HoldsOnEveryEtaleChart B S hS P
        (Stacks.AlgebraicGeometry.algebraicSpaceMap B S hS U
          ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B U.left.obj S U.left.property hS U.hom).obj
            ⟨_, hG⟩)).hom := by
    intro P hPlocal hPcomp hPbc hPetale hPV
    refine (Stacks.AlgebraicGeometry.Stack.holdsOnEveryEtaleChart_algebraicSpaceMap_iff_toYonedaId
      P U _ hG).mpr ?_
    let φ : V ⟶ Over.mk (𝟙 (B.obj U.left.property)) := Over.homMk V.hom (by simp)
    have hyonφ : yoneda.map φ = yonedaEquiv.symm x ≫
        Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property _ := by
      ext Z k
      exact Over.OverMorphism.ext (Over.w k)
    have hφ : P ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map φ) := hPV
    have hcomp : Stacks.AlgebraicGeometry.Space.HoldsOnEveryEtaleChart B U.left.obj U.left.property P
        (yonedaEquiv.symm x ≫ Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property _) := by
      rw [← hyonφ]
      exact Stacks.AlgebraicGeometry.Space.holdsOnEveryEtaleChart_yoneda_map B U.left.obj U.left.property
        hPlocal φ hφ
    have htfae := Stacks.AlgebraicGeometry.Space.holdsOnEveryEtaleChart_tfae B U.left.obj U.left.property P
      hPlocal hPcomp hPbc hPetale hG
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B U.left.obj U.left.property
        (Over.mk (𝟙 (B.obj U.left.property))))
      (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property _)
    have h6 : ∃ (W : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)
        (p : yoneda.obj W ⟶
          (StacksBridge.spaceRestriction B U.left.obj U.left.property F q).toFunctor),
        Stacks.AlgebraicGeometry.Space.IsSurjective B U.left.obj U.left.property p ∧
          Stacks.AlgebraicGeometry.Space.IsEtale B U.left.obj U.left.property p ∧
          Stacks.AlgebraicGeometry.Space.HoldsOnEveryEtaleChart B U.left.obj U.left.property P
            (p ≫ Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
              (StacksBridge.spaceRestriction B U.left.obj U.left.property F q).toFunctor) :=
      ⟨V, yonedaEquiv.symm x, hsurj, hetale, hcomp⟩
    exact (htfae.out 6 1).mp h6
  refine ⟨gen (@Flat.{u}) ?_ ?_ ?_ ?_ hVFlat,
    gen (@LocallyOfFinitePresentation.{u}) ?_ ?_ ?_ ?_ hVlfp⟩
  · exact Stacks.AlgebraicGeometry.Flat.isEtaleLocalOnSourceAndTarget
  · infer_instance
  · exact Flat.isStableUnderBaseChange
  · intro Z W g hg
    have := hg
    infer_instance
  · exact Stacks.AlgebraicGeometry.LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget
  · infer_instance
  · infer_instance
  · intro Z W g hg
    have := hg
    infer_instance

end HodgeAtoms.Stack
