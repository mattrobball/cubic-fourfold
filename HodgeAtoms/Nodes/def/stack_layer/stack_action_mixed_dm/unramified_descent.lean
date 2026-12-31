module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.lft_descends_along_flat_lfp_surjective
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap

/-! # Unramified étale presentations descend along affine fppf base change -/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

universe u

namespace HodgeAtoms.Stack

/-- An algebraic space over `T` has an unramified, locally finite type étale presentation
if its base change along an affine fppf cover of `T` has one. -/
@[blueprint "unramified_presentation_fppf_descent"]
theorem exists_unramified_etalePresentation_of_fppf {F : SchemePresheaf.{u}}
    (hF : Spaces.IsAlgebraicSpace F) {T T' : Scheme.{u}} (q : F ⟶ yoneda.obj T) (w : T' ⟶ T)
    [Flat w] [LocallyOfFinitePresentation w] [Surjective w] [QuasiCompact w]
    (h : ∃ π : EtalePresentation (pullback q (yoneda.map w)),
      FormallyUnramified (yoneda.preimage (π.a ≫ pullback.snd q (yoneda.map w))) ∧
        LocallyOfFiniteType (yoneda.preimage (π.a ≫ pullback.snd q (yoneda.map w)))) :
    ∃ π : EtalePresentation F, FormallyUnramified (yoneda.preimage (π.a ≫ q)) ∧
      LocallyOfFiniteType (yoneda.preimage (π.a ≫ q)) := by
  obtain ⟨π', hfu, hlft⟩ := h
  obtain ⟨U, a, ha⟩ := hF.exists_etaleAtlas
  refine ⟨⟨U, a, ha⟩, ?_⟩
  change FormallyUnramified (yoneda.preimage (a ≫ q)) ∧
    LocallyOfFiniteType (yoneda.preimage (a ≫ q))
  set u : U ⟶ T := yoneda.preimage (a ≫ q) with hu
  set u' := yoneda.preimage (π'.a ≫ pullback.snd q (yoneda.map w)) with hu'
  have hu1 : yoneda.map u = a ≫ q := yoneda.map_preimage _
  have hu'1 : yoneda.map u' = π'.a ≫ pullback.snd q (yoneda.map w) := yoneda.map_preimage _
  -- the base change of the atlas `a` along the cover
  let g : yoneda.obj (pullback u w) ⟶ pullback q (yoneda.map w) :=
    pullback.lift (yoneda.map (pullback.fst u w) ≫ a) (yoneda.map (pullback.snd u w))
      (by rw [Category.assoc, ← hu1, ← Functor.map_comp, ← Functor.map_comp, pullback.condition])
  have hg : IsPullback g (yoneda.map (pullback.fst u w)) (pullback.fst q (yoneda.map w)) a := by
    refine IsPullback.of_right (h₁₂ := pullback.snd q (yoneda.map w)) (v₁₃ := yoneda.map w)
      (h₂₂ := q) ?_ (by simp [g]) (IsPullback.of_hasPullback q (yoneda.map w)).flip
    have := (IsPullback.of_hasPullback u w).flip.map yoneda
    rw [← hu1]
    simpa [g] using this
  have hgEt : MorphismProperty.presheaf @Etale g :=
    (MorphismProperty.relative_isStableUnderBaseChange (P := @Etale) (F := yoneda)).of_isPullback
      hg.flip ha.etale
  have hgSurj : MorphismProperty.presheaf @Surjective g :=
    (MorphismProperty.relative_isStableUnderBaseChange (P := @Surjective) (F := yoneda)).of_isPullback
      hg.flip ha.surjective
  -- the common refinement of the two atlases of the base change
  have hrep := π'.isEtaleAtlas.etale.rep g
  let W := π'.isEtaleAtlas.etale.rep.pullback g
  let s : W ⟶ pullback u w := π'.isEtaleAtlas.etale.rep.snd g
  let t : W ⟶ π'.U := π'.isEtaleAtlas.etale.rep.fst' g
  have hW : IsPullback (yoneda.map t) (yoneda.map s) π'.a g := by
    have := π'.isEtaleAtlas.etale.rep.isPullback g
    simpa [t, s, W] using this
  have hsEt : Etale s := π'.isEtaleAtlas.etale.property g _ _ (π'.isEtaleAtlas.etale.rep.isPullback g)
  have hsSurj : Surjective s :=
    π'.isEtaleAtlas.surjective.property g _ _ (π'.isEtaleAtlas.etale.rep.isPullback g)
  have htEt : Etale t := by
    have : MorphismProperty.presheaf @Etale (yoneda.map t) :=
      (MorphismProperty.relative_isStableUnderBaseChange (P := @Etale) (F := yoneda)).of_isPullback
        hW.flip hgEt
    exact (MorphismProperty.relative_map_iff (F := yoneda) (P := @Etale)).1 this
  have hcomp : t ≫ u' = s ≫ pullback.snd u w := by
    apply yoneda.map_injective
    rw [Functor.map_comp, Functor.map_comp, hu'1, ← Category.assoc, hW.w, Category.assoc]
    simp [g]
  have h1 : FormallyUnramified (s ≫ pullback.snd u w) := by
    rw [← hcomp]
    exact MorphismProperty.comp_mem @FormallyUnramified t u' inferInstance hfu
  have h2 : LocallyOfFiniteType (s ≫ pullback.snd u w) := by
    rw [← hcomp]
    infer_instance
  have h3 : LocallyOfFiniteType (pullback.snd u w) :=
    lft_descends_along_flat_lfp_surjective s (pullback.snd u w) h2
  have h4 : FormallyUnramified (pullback.snd u w) := by
    haveI : Flat s :=
      ((AlgebraicGeometry.Etale.iff_flat_and_formallyUnramified (f := s)).1 ‹Etale s›).1
    haveI : LocallyOfFiniteType (pullback.snd u w) := h3
    haveI : LocallyOfFiniteType (s ≫ pullback.snd u w) := h2
    haveI : FormallyUnramified (s ≫ pullback.snd u w) := h1
    exact AlgebraicGeometry.FormallyUnramified.of_comp_surjective s (pullback.snd u w)
  constructor
  · exact MorphismProperty.of_isPullback_of_descendsAlong (P := @FormallyUnramified)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (IsPullback.of_hasPullback u w).flip
      ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ h4
  · have h5 : LocallyOfFiniteType (pullback.fst u w ≫ u) := by
      rw [pullback.condition]
      infer_instance
    exact lft_descends_along_flat_lfp_surjective (pullback.fst u w) u h5

end HodgeAtoms.Stack
