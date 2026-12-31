module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeProperty
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.ChangeOfBigSites
public import StacksFrontier.AlgebraicGeometry.Spaces.Category
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallerBase
public import StacksFrontier.AlgebraicGeometry.Spaces.SmoothMorphismProperty
public import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveFpqcLocalAtTarget
import StacksFrontier.AlgebraicGeometry.Stacks.RelativePropertyComp
import StacksFrontier.AlgebraicGeometry.Stacks.RelativePropertyRelocalize
import StacksFrontier.AlgebraicGeometry.Spaces.AdmissibleBlowupSmallerBase
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartSmallerBase
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleMorphisms
import StacksFrontier.AlgebraicGeometry.Spaces.Limits.ProperApproximation
import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedProperSurjective
import StacksFrontier.AlgebraicGeometry.Spaces.SmoothAtlas
import StacksFrontier.AlgebraicGeometry.Spaces.SmoothSourceLocalityTransfer
import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveOnPoints

/-!
# The chart scheme of the representing space is smooth and surjective over `U'`

Step of
`finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_small_self_atlas_field_injection`:
given the representing algebraic space `F0` over `U'` on `B0` from the presentation
transport point lemma, smooth and surjective over the terminal scheme through its
structural morphism, and an etale surjective scheme chart `(Ŝ, aS)` of `F0`, the
structure morphism `Ŝ → U'` of the chart scheme is smooth and surjective as a morphism
of schemes: it is the composite of the chart with the structural morphism of `F0`
relocalized to the terminal scheme, read through the Yoneda embedding.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- The structure morphism of an etale chart scheme of `F0` is smooth and surjective
over `U'`, given that the structural morphism of `F0` (read over the terminal scheme
through `algebraicSpaceMap`) is smooth and surjective. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_small_self_atlas_chart"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentation_transport_smallSelfAtlas_chart
    (B0 : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (U' : Scheme.{u})
    (hS0 : B0.Contains (⊤_ Scheme.{u})) (hU' : B0.Contains U')
    (F0 : (Stacks.AlgebraicGeometry.BigFppfOver B0 U' hU')ᵒᵖ ⥤ Type u)
    (hF0 : Stacks.AlgebraicGeometry.IsAlgebraicSpace B0 U' hU' F0)
    (hsmoothF0 : Stacks.AlgebraicGeometry.Space.smoothMorphismProperty B0 (⊤_ Scheme.{u}) hS0
      (Stacks.AlgebraicGeometry.algebraicSpaceMap B0 (⊤_ Scheme.{u}) hS0
        (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U'))
        ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B0 U' (⊤_ Scheme.{u}) hU' hS0
          (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U')).hom).obj
            ⟨F0, hF0⟩)))
    (hsurjF0 : Stacks.AlgebraicGeometry.Space.surjectiveMorphismProperty B0 (⊤_ Scheme.{u}) hS0
      (Stacks.AlgebraicGeometry.algebraicSpaceMap B0 (⊤_ Scheme.{u}) hS0
        (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U'))
        ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B0 U' (⊤_ Scheme.{u}) hU' hS0
          (Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U')).hom).obj
            ⟨F0, hF0⟩)))
    (Ŝ : Stacks.AlgebraicGeometry.BigFppfOver B0 U' hU') (aS : yoneda.obj Ŝ ⟶ F0)
    (hsurjS : (CategoryTheory.MorphismProperty.inverseImage
      (@AlgebraicGeometry.Surjective.{u} : CategoryTheory.MorphismProperty Scheme.{u})
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B0 U' hU')).presheaf aS)
    (hetS : (CategoryTheory.MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : CategoryTheory.MorphismProperty Scheme.{u})
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B0 U' hU')).presheaf aS) :
    Smooth Ŝ.hom.hom ∧ Surjective Ŝ.hom.hom := by
  classical
  set UU' := Stacks.AlgebraicGeometry.siteObject B0 (⊤_ Scheme.{u}) hS0 hU' (Limits.terminal.from U') with hUU'def
  set πS : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B0 U' hU').obj Ŝ ⟶ U' := Ŝ.hom.hom with hπSdef
  have hetU : Stacks.AlgebraicGeometry.Space.IsEtale B0 U' hU' aS :=
    (Stacks.AlgebraicGeometry.Space.isEtale_iff_presheaf_of_yoneda B0 U' hU' aS).mpr hetS
  have hsurjU : Stacks.AlgebraicGeometry.Space.IsSurjective B0 U' hU' aS :=
    (Stacks.AlgebraicGeometry.Space.presheafSurjective_iff_isSurjective_yoneda B0 U' hU' F0 hF0 Ŝ aS).mp hsurjS
  haveI : (Stacks.AlgebraicGeometry.Space.smoothMorphismProperty B0 (⊤_ Scheme.{u}) hS0).RespectsIso :=
    { precomp := fun {X Y Z} e _ f hf => Stacks.AlgebraicGeometry.Space.isSmooth_comp B0 (⊤_ Scheme.{u}) hS0
        X.property Y.property Z.property _ _
        (Stacks.AlgebraicGeometry.Space.isSmooth_of_isIso B0 (⊤_ Scheme.{u}) hS0 X.property Y.property e.hom) hf
      postcomp := fun {X Y Z} e _ f hf => Stacks.AlgebraicGeometry.Space.isSmooth_comp B0 (⊤_ Scheme.{u}) hS0
        X.property Y.property Z.property _ _
        hf (Stacks.AlgebraicGeometry.Space.isSmooth_of_isIso B0 (⊤_ Scheme.{u}) hS0 Y.property Z.property e.hom) }
  have hSmF0 : Stacks.AlgebraicGeometry.Space.IsSmooth B0 (⊤_ Scheme.{u}) hS0
      (Stacks.CategoryTheory.OverShriek.relocalizeToYoneda UU'.hom F0) :=
    (Stacks.AlgebraicGeometry.Stack.prop_algebraicSpaceMap_iff B0 (⊤_ Scheme.{u}) hS0
      (Stacks.AlgebraicGeometry.Space.smoothMorphismProperty B0 (⊤_ Scheme.{u}) hS0) UU' F0 hF0).mp hsmoothF0
  have hSurjF0 : Stacks.AlgebraicGeometry.Space.IsSurjective B0 (⊤_ Scheme.{u}) hS0
      (Stacks.CategoryTheory.OverShriek.relocalizeToYoneda UU'.hom F0) :=
    (Stacks.AlgebraicGeometry.Stack.prop_algebraicSpaceMap_iff B0 (⊤_ Scheme.{u}) hS0
      (Stacks.AlgebraicGeometry.Space.surjectiveMorphismProperty B0 (⊤_ Scheme.{u}) hS0) UU' F0 hF0).mp hsurjF0
  have hΛF0 : Stacks.AlgebraicGeometry.IsAlgebraicSpace B0 (⊤_ Scheme.{u}) hS0
      ((Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor UU'.hom).obj F0) :=
    Stacks.AlgebraicGeometry.Space.isAlgebraicSpace_relocalizePresheaf B0 (⊤_ Scheme.{u}) hS0 UU' F0 hF0
  have hSmChart : Stacks.AlgebraicGeometry.Space.IsSmooth B0 (⊤_ Scheme.{u}) hS0
      (Stacks.AlgebraicGeometry.Space.relocalizeChartHom B0 hU' hS0 UU'.hom aS) :=
    Stacks.AlgebraicGeometry.Space.isSmooth_of_isEtale B0 (⊤_ Scheme.{u}) hS0 hΛF0
      ((Stacks.AlgebraicGeometry.Space.isEtale_relocalizeChartHom_iff B0 hU' hS0 UU'.hom hF0 aS).mpr hetU)
  have hSurjChart : Stacks.AlgebraicGeometry.Space.IsSurjective B0 (⊤_ Scheme.{u}) hS0
      (Stacks.AlgebraicGeometry.Space.relocalizeChartHom B0 hU' hS0 UU'.hom aS) :=
    (Stacks.AlgebraicGeometry.Space.isSurjective_relocalizeChartHom_iff B0 hU' hS0 UU'.hom aS).mpr hsurjU
  have hcompEq : Stacks.AlgebraicGeometry.Space.relocalizeChartHom B0 hU' hS0 UU'.hom aS ≫
        Stacks.CategoryTheory.OverShriek.relocalizeToYoneda UU'.hom F0 =
      ((Stacks.CategoryTheory.OverShriek.relocalizeYonedaIso UU'.hom).inv.app Ŝ ≫
        (Stacks.AlgebraicGeometry.relocalizedYonedaIso B0 (B0.obj hU') (B0.obj hS0) UU'.hom Ŝ).hom) ≫
        yoneda.map (Stacks.AlgebraicGeometry.relocalizeOverHom B0 U' (⊤_ Scheme.{u}) hU' hS0 UU'.hom Ŝ) := by
    rw [Stacks.AlgebraicGeometry.Space.relocalizeChartHom, Category.assoc, Category.assoc,
      Stacks.AlgebraicGeometry.relocalizeToYoneda_naturality B0 U' (⊤_ Scheme.{u}) hU' hS0 UU'.hom aS,
      Stacks.AlgebraicGeometry.Space.relocalizeToYoneda_yoneda_eq B0 (⊤_ Scheme.{u}) hS0 hU' UU'.hom Ŝ]
    rfl
  have hSmYoneda : Stacks.AlgebraicGeometry.Space.IsSmooth B0 (⊤_ Scheme.{u}) hS0
      (yoneda.map (Stacks.AlgebraicGeometry.relocalizeOverHom B0 U' (⊤_ Scheme.{u}) hU' hS0 UU'.hom Ŝ)) := by
    have hcomp := Stacks.AlgebraicGeometry.Space.isSmooth_comp B0 (⊤_ Scheme.{u}) hS0
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B0 (⊤_ Scheme.{u}) hS0 ((Over.map UU'.hom).obj Ŝ))
      hΛF0
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B0 (⊤_ Scheme.{u}) hS0 (Over.mk UU'.hom)) _ _ hSmChart hSmF0
    rw [hcompEq] at hcomp
    have h2 := Stacks.AlgebraicGeometry.Space.isSmooth_comp B0 (⊤_ Scheme.{u}) hS0
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B0 (⊤_ Scheme.{u}) hS0 ((Over.map UU'.hom).obj Ŝ))
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B0 (⊤_ Scheme.{u}) hS0 ((Over.map UU'.hom).obj Ŝ))
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B0 (⊤_ Scheme.{u}) hS0 (Over.mk UU'.hom))
      (inv ((Stacks.CategoryTheory.OverShriek.relocalizeYonedaIso UU'.hom).inv.app Ŝ ≫
        (Stacks.AlgebraicGeometry.relocalizedYonedaIso B0 (B0.obj hU') (B0.obj hS0) UU'.hom Ŝ).hom))
      (((Stacks.CategoryTheory.OverShriek.relocalizeYonedaIso UU'.hom).inv.app Ŝ ≫
        (Stacks.AlgebraicGeometry.relocalizedYonedaIso B0 (B0.obj hU') (B0.obj hS0) UU'.hom Ŝ).hom) ≫
        yoneda.map (Stacks.AlgebraicGeometry.relocalizeOverHom B0 U' (⊤_ Scheme.{u}) hU' hS0 UU'.hom Ŝ))
      (Stacks.AlgebraicGeometry.Space.isSmooth_of_isIso B0 (⊤_ Scheme.{u}) hS0
        (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B0 (⊤_ Scheme.{u}) hS0 ((Over.map UU'.hom).obj Ŝ))
        (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B0 (⊤_ Scheme.{u}) hS0 ((Over.map UU'.hom).obj Ŝ))
        (inv ((Stacks.CategoryTheory.OverShriek.relocalizeYonedaIso UU'.hom).inv.app Ŝ ≫
          (Stacks.AlgebraicGeometry.relocalizedYonedaIso B0 (B0.obj hU') (B0.obj hS0) UU'.hom Ŝ).hom))) hcomp
    simpa [Category.assoc] using h2
  have hSurjYoneda : Stacks.AlgebraicGeometry.Space.IsSurjective B0 (⊤_ Scheme.{u}) hS0
      (yoneda.map (Stacks.AlgebraicGeometry.relocalizeOverHom B0 U' (⊤_ Scheme.{u}) hU' hS0 UU'.hom Ŝ)) := by
    have hcomp := Stacks.AlgebraicGeometry.Space.isSurjective_comp B0 (⊤_ Scheme.{u}) hS0 hSurjChart hSurjF0
    rw [hcompEq] at hcomp
    have h2 := Stacks.AlgebraicGeometry.Space.isSurjective_comp B0 (⊤_ Scheme.{u}) hS0
      (Stacks.AlgebraicGeometry.Space.isSurjective_of_isIso B0 (⊤_ Scheme.{u}) hS0
        (inv ((Stacks.CategoryTheory.OverShriek.relocalizeYonedaIso UU'.hom).inv.app Ŝ ≫
          (Stacks.AlgebraicGeometry.relocalizedYonedaIso B0 (B0.obj hU') (B0.obj hS0) UU'.hom Ŝ).hom))) hcomp
    simpa [Category.assoc] using h2
  exact ⟨Stacks.AlgebraicGeometry.Space.smooth_toScheme_map_of_isSmooth_yoneda_map B0 (⊤_ Scheme.{u}) hS0 _ hSmYoneda,
    Stacks.AlgebraicGeometry.Space.surjective_toScheme_map_of_isSurjective_yoneda_map B0 (⊤_ Scheme.{u}) hS0 _ hSurjYoneda⟩

end HodgeAtoms.Stack
