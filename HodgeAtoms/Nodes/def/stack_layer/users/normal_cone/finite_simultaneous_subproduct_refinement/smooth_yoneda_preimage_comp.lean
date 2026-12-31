module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import StacksFrontier.AlgebraicGeometry.Descent.SmoothDescent

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- If `q : F → h_T` is smooth on some étale presentation of the presheaf `F` and `g : h_Z → F`
has étale base changes along schemes, then the morphism of schemes `Z → T` given by `g ≫ q` is
smooth. -/
@[blueprint "smooth_yoneda_preimage_comp"]
theorem smooth_yonedaPreimage_comp {F : SchemePresheaf.{u}} {T : Scheme.{u}}
    (q : F ⟶ yoneda.obj T) (hq : HoldsViaSome @Smooth q) {Z : Scheme.{u}}
    (g : yoneda.obj Z ⟶ F) (hg : MorphismProperty.presheaf @Etale g) :
    Smooth (yoneda.preimage (g ≫ q)) := by
  haveI : MorphismProperty.RespectsIso (@Etale : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hiso : ∀ {F G : SchemePresheaf.{u}} (e : F ≅ G), MorphismProperty.presheaf @Etale e.hom := by
    intro F G e
    apply MorphismProperty.relative.of_exists
    intro Z g
    refine ⟨Z, g ≫ e.inv, 𝟙 Z, IsPullback.of_vert_isIso ⟨?_⟩, inferInstance⟩
    simp
  have hEtaleMult : MorphismProperty.IsMultiplicative (@Etale) := inferInstance
  haveI : MorphismProperty.IsStableUnderComposition (@Etale) :=
    hEtaleMult.toIsStableUnderComposition
  haveI : MorphismProperty.IsStableUnderComposition (MorphismProperty.presheaf @Etale) :=
    MorphismProperty.relative_isStableUnderComposition (P := @Etale) (F := yoneda)
  obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists q).mp hq
  have hrep := π.isEtaleAtlas.relativelyRepresentable
  have hpb := hrep.isPullback g
  have hfst : MorphismProperty.presheaf @Etale (yoneda.map (hrep.fst' g)) := by
    have h1 : MorphismProperty.presheaf @Etale (pullback.fst π.a g) := by
      haveI : (MorphismProperty.presheaf @Etale).IsStableUnderBaseChange :=
        MorphismProperty.relative_isStableUnderBaseChange @Etale
      exact MorphismProperty.pullback_fst π.a g hg
    rw [hrep.map_fst' g, ← hpb.isoPullback_hom_fst]
    haveI : MorphismProperty.RespectsIso @Etale :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    haveI : MorphismProperty.ContainsIdentities @Etale := ⟨fun X => inferInstance⟩
    exact MorphismProperty.comp_mem _ _ _ (hiso hpb.isoPullback) h1
  have hetfst : Etale (hrep.fst' g) := MorphismProperty.of_relative_map hfst
  have hetsnd : Etale (hrep.snd g) := π.isEtaleAtlas.etale_snd g
  have hsursnd : Surjective (hrep.snd g) := π.isEtaleAtlas.surjective_snd g
  have hcomp : hrep.snd g ≫ yoneda.preimage (g ≫ q) =
      hrep.fst' g ≫ yoneda.preimage (π.a ≫ q) := by
    apply yoneda.map_injective
    simp only [Functor.map_comp, Functor.map_preimage, hrep.map_fst' g, ← Category.assoc,
      hpb.w]
  haveI := hetfst
  haveI := hetsnd
  haveI := hsursnd
  have hsmoothcomp : Smooth (hrep.snd g ≫ yoneda.preimage (g ≫ q)) := by
    rw [hcomp]
    exact MorphismProperty.comp_mem _ _ _ inferInstance hπ
  haveI := hsmoothcomp
  exact Stacks.Smooth.smooth_of_comp_surjective_smooth (hrep.snd g)
    (yoneda.preimage (g ≫ q))


end HodgeAtoms.Stack
