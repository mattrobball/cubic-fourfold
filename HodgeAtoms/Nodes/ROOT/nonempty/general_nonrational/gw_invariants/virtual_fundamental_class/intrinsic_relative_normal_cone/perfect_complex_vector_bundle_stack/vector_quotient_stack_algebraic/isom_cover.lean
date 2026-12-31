module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.rigid_atlas.finite_diagonal.stable_map_slice_finite_isom
import Mathlib.CategoryTheory.Comma.Over.Pullback
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent
import TauCeti.AlgebraicGeometry.Descent.Fppf

/-!
# The scheme of isomorphisms of two objects of a quotient stack is a cover

Let `G` be a group scheme over a scheme `S` acting on an `S`-scheme `P` whose structure map
`P ⟶ S` is an isomorphism, and let `q₁ q₂` be two objects of the quotient stack `[P/G]` over an
`S`-scheme `U`. If a scheme `E` over `U` represents the sheaf of isomorphisms from `q₁` to `q₂`,
and `G ⟶ S` is surjective and locally of finite presentation, then `E ⟶ U` is surjective and
locally of finite presentation: the two covering properties of the diagonal of the quotient
stack that are not already in `quotient_slice_isom_flat` and
`quotient_slice_isom_affine_representable`.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}}

/-- Let `G` be a group scheme over a scheme `S` acting on an `S`-scheme `P` whose structure map
is an isomorphism, with `G` surjective and locally of finite presentation over `S`. Let `q₁` and
`q₂` be objects of the quotient stack `[P/G]` over an `S`-scheme `U`. If a scheme `E` over `U`
represents the sheaf of isomorphisms from `q₁` to `q₂`, then `E` is surjective and locally of
finite presentation over `U`. -/
@[blueprint "quotient_slice_isom_cover"]
theorem quotientSlice_isom_isCover (G P : Over S) [GrpObj G] [ModObj G P]
    [Surjective G.hom] [LocallyOfFinitePresentation G.hom] [IsIso P.hom]
    (U : Over S) (q₁ q₂ : QuotientStackObj G P U) (E : Over U.left)
    (e : yoneda.obj E ≅
      (Over.iteratedSliceBackward U).op ⋙ (quotientSlice G P).presheafHom q₁ q₂) :
    Surjective E.hom ∧ LocallyOfFinitePresentation E.hom := by
  let V : Over S := pullback q₁.π q₂.π
  let σ₁ : V ⟶ q₁.E := pullback.fst q₁.π q₂.π
  let σ₂ : V ⟶ q₂.E := pullback.snd q₁.π q₂.π
  let p : V ⟶ U := σ₁ ≫ q₁.π
  have hpb : IsPullback σ₁.left σ₂.left q₁.π.left q₂.π.left :=
    (IsPullback.of_hasPullback q₁.π q₂.π).map (Over.forget S)
  have hsurj : Surjective p.left := by
    have : Surjective σ₁.left :=
      MorphismProperty.of_isPullback (P := (@Surjective : MorphismProperty Scheme.{u}))
        hpb.flip q₂.isTorsor.isSurjective
    have : Surjective q₁.π.left := q₁.isTorsor.isSurjective
    change Surjective (σ₁.left ≫ q₁.π.left)
    infer_instance
  have hflat : Flat p.left := by
    have : Flat σ₁.left := MorphismProperty.of_isPullback hpb.flip q₂.isTorsor.isFlat
    have : Flat q₁.π.left := q₁.isTorsor.isFlat
    change Flat (σ₁.left ≫ q₁.π.left)
    infer_instance
  have hlfp : LocallyOfFinitePresentation p.left := by
    have : LocallyOfFinitePresentation σ₁.left :=
      MorphismProperty.of_isPullback hpb.flip q₂.isTorsor.locallyOfFinitePresentation
    have : LocallyOfFinitePresentation q₁.π.left := q₁.isTorsor.locallyOfFinitePresentation
    change LocallyOfFinitePresentation (σ₁.left ≫ q₁.π.left)
    infer_instance
  let F : (Over U.left)ᵒᵖ ⥤ Type u :=
    (Over.iteratedSliceBackward U).op ⋙ (quotientSlice G P).presheafHom q₁ q₂
  have heF : yoneda.obj E ≅ F := e
  let er : F.RepresentableBy E := Functor.representableByEquiv.symm heF
  let α : (G ⊗ P).left ⟶ (P ⊗ P).left :=
    (CartesianMonoidalCategory.lift γ[G, P] (snd G P)).left
  let b : V.left ⟶ (P ⊗ P).left :=
    (CartesianMonoidalCategory.lift (σ₁ ≫ q₁.eps) (σ₂ ≫ q₂.eps)).left
  obtain ⟨eV⟩ := quotientSlice_presheafHom_localRep G P U q₁ q₂ V σ₁ σ₂ p rfl
    pullback.condition.symm
  have eV' : ((Over.map p.left).op ⋙ F).RepresentableBy (Over.mk (pullback.snd α b)) := eV
  let e'' : ((Over.map p.left).op ⋙ F).RepresentableBy ((Over.pullback p.left).obj E) :=
    { homEquiv := fun {T} => ((Over.mapPullbackAdj p.left).homEquiv T E).symm.trans er.homEquiv
      homEquiv_comp := fun {T T'} f g => by
        change er.homEquiv (((Over.mapPullbackAdj p.left).homEquiv T E).symm (f ≫ g)) = _
        rw [Adjunction.homEquiv_naturality_left_symm, er.homEquiv_comp]
        rfl }
  let i : Over.mk (pullback.snd α b) ≅ (Over.pullback p.left).obj E := eV'.uniqueUpToIso e''
  have hi : i.inv.left ≫ pullback.snd α b = pullback.snd E.hom p.left := Over.w i.inv
  have hαsurj : Surjective α := by
    have h₁ : Surjective (snd G P).left :=
      MorphismProperty.of_isPullback (P := (@Surjective : MorphismProperty Scheme.{u}))
        (IsPullback.of_hasPullback G.hom P.hom) inferInstance
    haveI h₂ : IsIso (snd P P).left := inferInstanceAs (IsIso (pullback.snd P.hom P.hom))
    have h : (CartesianMonoidalCategory.lift γ[G, P] (snd G P)).left ≫ (snd P P).left =
        (snd G P).left := by
      rw [← Over.comp_left, CartesianMonoidalCategory.lift_snd]
    exact (MorphismProperty.cancel_right_of_respectsIso (@Surjective) _ (snd P P).left).mp
      (h.symm ▸ h₁)
  have hαlfp : LocallyOfFinitePresentation α := by
    have h₁ : LocallyOfFinitePresentation (snd G P).left :=
      MorphismProperty.of_isPullback
        (P := (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}))
        (IsPullback.of_hasPullback G.hom P.hom) inferInstance
    haveI h₂ : IsIso (snd P P).left := inferInstanceAs (IsIso (pullback.snd P.hom P.hom))
    have h : (CartesianMonoidalCategory.lift γ[G, P] (snd G P)).left ≫ (snd P P).left =
        (snd G P).left := by
      rw [← Over.comp_left, CartesianMonoidalCategory.lift_snd]
    exact (MorphismProperty.cancel_right_of_respectsIso (@LocallyOfFinitePresentation) _
      (snd P P).left).mp (h.symm ▸ h₁)
  constructor
  · have hloc : Surjective (pullback.snd α b) :=
      MorphismProperty.of_isPullback (P := (@Surjective : MorphismProperty Scheme.{u}))
        (IsPullback.of_hasPullback α b) hαsurj
    have hs : Surjective (pullback.snd E.hom p.left) := by
      rw [← hi]
      exact MorphismProperty.RespectsIso.precomp (@Surjective) i.inv.left
        (pullback.snd α b) hloc
    have hcomp : Surjective (pullback.fst E.hom p.left ≫ E.hom) := by
      rw [pullback.condition]
      exact ⟨fun x => by
        obtain ⟨y, hy⟩ := hsurj.surj x
        obtain ⟨z, hz⟩ := hs.surj y
        exact ⟨z, by simp only [Scheme.Hom.comp_apply, hz, hy]⟩⟩
    exact @Surjective.of_comp _ _ _ (pullback.fst E.hom p.left) E.hom hcomp
  · have hloc : LocallyOfFinitePresentation (pullback.snd α b) :=
      MorphismProperty.of_isPullback
        (P := (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}))
        (IsPullback.of_hasPullback α b) hαlfp
    have hs : LocallyOfFinitePresentation (pullback.snd E.hom p.left) := by
      rw [← hi]
      exact MorphismProperty.RespectsIso.precomp (@LocallyOfFinitePresentation) i.inv.left
        (pullback.snd α b) hloc
    exact MorphismProperty.of_pullback_snd_of_descendsAlong
      (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
      ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hs

end HodgeAtoms.Stack
