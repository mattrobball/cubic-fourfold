module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeProperty
public import StacksFrontier.AlgebraicGeometry.Spaces.SmoothMorphismProperty
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
import StacksFrontier.AlgebraicGeometry.Stacks.FiniteHilbert.LciLocusSurjective
import StacksFrontier.AlgebraicGeometry.Stacks.SmoothLocusChangeOfBase
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.SchemeTheoreticImageSiteOpen
import StacksFrontier.AlgebraicGeometry.Spaces.Immersions
import StacksFrontier.AlgebraicGeometry.Spaces.SmoothOverField

/-!
# Smoothness reflection for a restricted algebraic space

Step of `finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection`: if the restriction
to a big fppf site of a TauCeti algebraic space `F` over a scheme `U` is isomorphic to an
algebraic space `G` over `U` on that site whose structural morphism to `U`, read over the
ambient base, is smooth, and `F` has an etale presentation by a scheme of the site, then the
projection `F -> h_U` is smooth read on some etale presentation on all schemes. This is the
reverse direction of `def.stack_layer.stacks_bridge.space_restriction_smooth`.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Reverse smoothness for spaces: smoothness of the structural morphism of a representing
algebraic space on a big fppf site reflects to smoothness of the projection of the extended
TauCeti algebraic space, read on some etale presentation. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection_smooth"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection_smooth
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (F : SchemePresheaf.{u})
    (hF : Spaces.IsAlgebraicSpace F) (q : F ⟶ yoneda.obj U.left.obj)
    (π : EtalePresentation F) (hπ : B.Contains π.U)
    (G : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ ⥤ Type u)
    (hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B U.left.obj U.left.property G)
    (_hiso : Nonempty ((StacksBridge.spaceRestriction B U.left.obj U.left.property F q).toFunctor ≅ G))
    (hsm : Stacks.AlgebraicGeometry.Space.smoothMorphismProperty B S hS (Stacks.AlgebraicGeometry.algebraicSpaceMap B S hS U
      ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B U.left.obj S U.left.property hS U.hom).obj ⟨G, hG⟩))) :
    HoldsViaSome @Smooth q := by
  obtain ⟨V, x, e, he, key⟩ :=
    StacksBridge.exists_chart_spaceRestriction B U.left.obj U.left.property F q π hπ
  obtain ⟨α⟩ := _hiso
  have hyon : ∀ {X Y : Scheme.{u}} (f : yoneda.obj X ⟶ yoneda.obj Y),
      yoneda.preimage f = yonedaEquiv f := by
    intro X Y f
    rw [← yonedaEquiv_yoneda_map (yoneda.preimage f), Functor.map_preimage]
  have ha0 : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property)).presheaf
      (yonedaEquiv.symm x) :=
    key _ π.isEtaleAtlas.etale
  have haG_eq : yonedaEquiv.symm (α.hom.app (op V) x) =
      yonedaEquiv.symm x ≫ α.hom := by
    apply yonedaEquiv.injective
    simp [yonedaEquiv_comp]
  have : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property)).ContainsIdentities :=
    ⟨fun X => by
      show Etale ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map (𝟙 X))
      rw [CategoryTheory.Functor.map_id]
      infer_instance⟩
  have haG : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property)).presheaf
      (yonedaEquiv.symm (α.hom.app (op V) x)) := by
    rw [haG_eq]
    exact Stacks.AlgebraicGeometry.Space.presheafEtale_comp B U.left.obj U.left.property ha0
      (Stacks.CategoryTheory.MorphismProperty.presheaf_of_isIso _ α.hom)
  have hchart : Stacks.AlgebraicGeometry.Space.HoldsOnEveryEtaleChart B U.left.obj U.left.property
      (@Smooth.{u}) (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property G) :=
    (Stacks.AlgebraicGeometry.Stack.holdsOnEveryEtaleChart_algebraicSpaceMap_iff_toYonedaId
      (@Smooth.{u}) U G hG).mp hsm
  let φ : V ⟶ Over.mk (𝟙 (B.obj U.left.property)) := Over.homMk V.hom (by simp)
  have hyonφ : yoneda.map φ = yonedaEquiv.symm (α.hom.app (op V) x) ≫
      Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property G := by
    ext Z k
    exact Over.OverMorphism.ext (Over.w k)
  have hb : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property)).presheaf
      (𝟙 (yoneda.obj (Over.mk (𝟙 (B.obj U.left.property))))) :=
    Stacks.AlgebraicGeometry.Space.etale_presheaf_id_yoneda B U.left.obj U.left.property _
  have hsmV : Smooth ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map φ) :=
    hchart V (Over.mk (𝟙 (B.obj U.left.property)))
      (yonedaEquiv.symm (α.hom.app (op V) x))
      (𝟙 (yoneda.obj (Over.mk (𝟙 (B.obj U.left.property))))) φ haG hb
      (by simpa using hyonφ)
  have hsmV' : Smooth (B.inclusion.map V.hom) := hsmV
  have hcomp : Smooth (e.hom ≫ yonedaEquiv (π.a ≫ q)) := by
    rw [he]
    exact hsmV'
  have hsmπ : Smooth (yonedaEquiv (π.a ≫ q)) :=
    (Stacks.AlgebraicGeometry.Stack.smooth_iso_comp_iff e.hom _).mp hcomp
  exact ⟨π, by rw [hyon]; exact hsmπ⟩

end HodgeAtoms.Stack
