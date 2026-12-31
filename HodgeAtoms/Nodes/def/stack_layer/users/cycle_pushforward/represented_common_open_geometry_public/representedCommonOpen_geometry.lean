module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.points_topology
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.MorphismProperty.Representable
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry_public.open_immersion_chart_geometry

/-! # A common represented open of two dense represented opens

On the category of all schemes (any universe `u`, no base): two schemes mapping by representable
open immersions with dense image into isomorphic presheaves of sets meet in a represented pullback
whose projections are open immersions with dense range. -/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u








/-- Postcomposition with an isomorphism of presheaves preserves dense range on points. -/
private theorem denseRange_comp_iso {X Y Z : SchemePresheaf.{u}}
    (φ : X ⟶ Y) (e : Y ≅ Z) (hd : DenseRange (Points.map φ)) :
    DenseRange (Points.map (φ ≫ e.hom)) := by
  have hfun : Points.map (φ ≫ e.hom) = Points.map e.hom ∘ Points.map φ :=
    funext fun x => pointsMap_comp φ e.hom x
  unfold DenseRange at hd ⊢
  rw [dense_iff_closure_eq, hfun, Set.range_comp]
  have hh : IsHomeomorph (Points.map e.hom) := pointsMap_isHomeomorph e.hom
  rw [← hh.image_closure, hd.closure_eq, Set.image_univ]
  exact hh.surjective.range_eq

/-- For two presheaves of sets `M₁`, `M₂` on the category of all schemes, an isomorphism
`e : M₁ ≅ M₂` and two schemes `V₁`, `V₂` with representable open immersions `j₁ : h_{V₁} ⟶ M₁`,
`j₂ : h_{V₂} ⟶ M₂` whose induced maps on points `|V₁| → |M₁|`, `|V₂| → |M₂|` have dense range
determine the represented pullback `W` of `j₂` and `j₁ ≫ e`: its projection `W ⟶ V₂` is an open
immersion, and both projections `W ⟶ V₂` and `W ⟶ V₁` have dense range. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.represented_common_open_geometry"]
theorem representedCommonOpen_geometry (M₁ M₂ : SchemePresheaf.{u}) (e : M₁ ≅ M₂)
    (V₁ V₂ : Scheme.{u}) (j₁ : yoneda.obj V₁ ⟶ M₁) (j₂ : yoneda.obj V₂ ⟶ M₂)
    (hj₁ : (@IsOpenImmersion).presheaf j₁) (hj₂ : (@IsOpenImmersion).presheaf j₂)
    (hd₁ : DenseRange (Points.map j₁)) (hd₂ : DenseRange (Points.map j₂)) :
    IsOpenImmersion (hj₂.rep.fst' (j₁ ≫ e.hom)) ∧
      DenseRange (hj₂.rep.snd (j₁ ≫ e.hom)) ∧
      DenseRange (hj₂.rep.fst' (j₁ ≫ e.hom)) := by
  -- `j₁ ≫ e.hom` stays a representable open immersion, so the pullback square is symmetric.
  have hj₁e : (@IsOpenImmersion).presheaf (j₁ ≫ e.hom) :=
    MorphismProperty.RespectsIso.postcomp _ e.hom j₁ hj₁
  -- `fst'` equals `symmetry ≫ snd`, an isomorphism followed by an open immersion.
  have hopen : IsOpenImmersion (hj₂.rep.fst' (j₁ ≫ e.hom)) := by
    rw [← hj₂.rep.symmetry_snd (g := j₁ ≫ e.hom) hj₁e.rep]
    have := hj₁e.property_snd j₂
    infer_instance
  -- `snd` lands in `V₁`. Density of `j₂` makes that image dense.
  have hdenseSnd : DenseRange (hj₂.rep.snd (j₁ ≫ e.hom)) :=
    pullbackSnd_denseRange j₂ hj₂ (j₁ ≫ e.hom) hj₁e hd₂
  -- `fst'` is the symmetric projection, up to the pullback isomorphism.
  have hdenseOther : DenseRange (hj₁e.rep.snd j₂) :=
    pullbackSnd_denseRange (j₁ ≫ e.hom) hj₁e j₂ hj₂ (denseRange_comp_iso j₁ e hd₁)
  have hsymSurj : Function.Surjective (hj₂.rep.symmetry (g := j₁ ≫ e.hom) hj₁e.rep) :=
    (Scheme.Hom.homeomorph (hj₂.rep.symmetry (g := j₁ ≫ e.hom) hj₁e.rep)).surjective
  have hdenseFst : DenseRange (hj₂.rep.fst' (j₁ ≫ e.hom)) := by
    have hfeq : ⇑(hj₂.rep.symmetry (g := j₁ ≫ e.hom) hj₁e.rep ≫ hj₁e.rep.snd j₂) =
        ⇑(hj₁e.rep.snd j₂) ∘ ⇑(hj₂.rep.symmetry (g := j₁ ≫ e.hom) hj₁e.rep) :=
      funext fun x => Scheme.Hom.comp_apply _ _ x
    unfold DenseRange at hdenseOther ⊢
    rw [← hj₂.rep.symmetry_snd (g := j₁ ≫ e.hom) hj₁e.rep, hfeq, Set.range_comp,
      hsymSurj.range_eq, Set.image_univ]
    exact hdenseOther
  exact ⟨hopen, hdenseSnd, hdenseFst⟩

end HodgeAtoms.Stack
