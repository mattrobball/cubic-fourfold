module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeProperty
public import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveFpqcLocalAtTarget
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import StacksFrontier.AlgebraicGeometry.Stacks.RelativePropertyRelocalize
import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveOnPoints
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartSmallerBase
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.UniversallyClosed
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleRelocalizeModulePullback
import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedProperSurjective
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.IsomorphismLocusOnBase

/-!
# Surjectivity reflection for a restricted algebraic space

Step of `finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection`: if the restriction
to a big fppf site of a TauCeti algebraic space `F` over a scheme `U` is isomorphic to an
algebraic space `G` over `U` on that site whose structural morphism to `U`, read over the
ambient base, is surjective, and `F` has an etale presentation by a scheme of the site, then
the projection `F -> h_U` is surjective read on some etale presentation on all schemes. This
is the reverse direction of `def.stack_layer.stacks_bridge.space_restriction_surjective`.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Reverse surjectivity for spaces: surjectivity of the structural morphism of a representing
algebraic space on a big fppf site reflects to surjectivity of the projection of the extended
TauCeti algebraic space, read on some etale presentation. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection_surjective"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection_surjective
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (F : SchemePresheaf.{u})
    (hF : Spaces.IsAlgebraicSpace F) (q : F ⟶ yoneda.obj U.left.obj)
    (π : EtalePresentation F) (hπ : B.Contains π.U)
    (G : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ ⥤ Type u)
    (hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B U.left.obj U.left.property G)
    (_hiso : Nonempty ((StacksBridge.spaceRestriction B U.left.obj U.left.property F q).toFunctor ≅ G))
    (hsu : Stacks.AlgebraicGeometry.Space.surjectiveMorphismProperty B S hS (Stacks.AlgebraicGeometry.algebraicSpaceMap B S hS U
      ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B U.left.obj S U.left.property hS U.hom).obj ⟨G, hG⟩))) :
    HoldsViaSome @Surjective q := by
  obtain ⟨V, x, e, he, key⟩ :=
    StacksBridge.exists_chart_spaceRestriction B U.left.obj U.left.property F q π hπ
  obtain ⟨eG⟩ := _hiso
  let chartG : yoneda.obj V ⟶ G := yonedaEquiv.symm x ≫ eG.hom
  have hcR : Stacks.AlgebraicGeometry.Space.IsSurjective B U.left.obj U.left.property (yonedaEquiv.symm x) :=
    Stacks.AlgebraicGeometry.Space.isSurjective_of_presheafSurjective _ _ _ _ (key _ π.isEtaleAtlas.surjective)
  have hcG : Stacks.AlgebraicGeometry.Space.IsSurjective B U.left.obj U.left.property chartG :=
    Stacks.AlgebraicGeometry.Space.isSurjective_comp _ _ _ hcR (Stacks.AlgebraicGeometry.Space.isSurjective_of_isIso _ _ _ _)
  have hstr : Stacks.AlgebraicGeometry.Space.IsSurjective B S hS (Stacks.CategoryTheory.OverShriek.relocalizeToYoneda U.hom G) :=
    (Stacks.AlgebraicGeometry.Stack.prop_algebraicSpaceMap_iff B S hS (Stacks.AlgebraicGeometry.Space.surjectiveMorphismProperty B S hS)
      U G hG).1 hsu
  have hmap : Stacks.AlgebraicGeometry.Space.IsSurjective B S hS
      ((Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor U.hom).map chartG) :=
    (Stacks.AlgebraicGeometry.Space.isSurjective_relocalize_iff B U.left.obj U.left.property S hS U.hom chartG).2 hcG
  have hchartS : Stacks.AlgebraicGeometry.Space.IsSurjective B S hS
      (Stacks.AlgebraicGeometry.relocalizeChart B U.left.obj S U.left.property hS U.hom chartG) := by
    rw [Stacks.AlgebraicGeometry.Space.relocalizeChart_eq]
    exact Stacks.AlgebraicGeometry.Space.isSurjective_comp _ _ _ (Stacks.AlgebraicGeometry.Space.isSurjective_of_isIso _ _ _ _) hmap
  have hcomp :
      Stacks.AlgebraicGeometry.relocalizeChart B U.left.obj S U.left.property hS U.hom chartG ≫
          Stacks.CategoryTheory.OverShriek.relocalizeToYoneda U.hom G =
        yoneda.map (Stacks.AlgebraicGeometry.relocalizeOverHom B U.left.obj S U.left.property hS U.hom V) :=
    Stacks.AlgebraicGeometry.relocalizeChart_comp_relocalizeToYoneda B U.left.obj S U.left.property hS U.hom chartG
  have hsurj_yon : Stacks.AlgebraicGeometry.Space.IsSurjective B S hS
      (yoneda.map (Stacks.AlgebraicGeometry.relocalizeOverHom B U.left.obj S U.left.property hS U.hom V)) := by
    rw [← hcomp]
    exact Stacks.AlgebraicGeometry.Space.isSurjective_comp _ _ _ hchartS hstr
  have hVsurj : Surjective (B.inclusion.map V.hom) := by
    have h := Stacks.AlgebraicGeometry.Space.surjective_toScheme_map_of_isSurjective_yoneda_map B S hS _ hsurj_yon
    exact h
  have hfinal : Surjective (yonedaEquiv (π.a ≫ q)) := by
    have hf_eq : yonedaEquiv (π.a ≫ q) = e.inv ≫ B.inclusion.map V.hom := by
      rw [← he]
      simp
    rw [hf_eq]
    have := hVsurj
    infer_instance
  have hpre : yoneda.preimage (π.a ≫ q) = yonedaEquiv (π.a ≫ q) := by
    rw [← yonedaEquiv_yoneda_map (yoneda.preimage (π.a ≫ q)), Functor.map_preimage]
  refine (holdsViaSome_iff_exists q).2 ⟨π, ?_⟩
  rw [hpre]
  exact hfinal

end HodgeAtoms.Stack
