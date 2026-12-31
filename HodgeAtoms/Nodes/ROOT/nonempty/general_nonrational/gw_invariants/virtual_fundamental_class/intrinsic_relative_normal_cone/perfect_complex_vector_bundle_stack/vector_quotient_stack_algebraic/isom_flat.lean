module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.rigid_atlas.finite_diagonal.stable_map_slice_finite_isom
import Mathlib.CategoryTheory.Comma.Over.Pullback
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent

/-!
# The scheme of isomorphisms of two torsor objects is flat when the group is flat
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe u

namespace HodgeAtoms.Stack

/-- If a presheaf on schemes over `U` is represented by `E`, and its restriction to schemes over a
flat surjective quasi-compact `p : V ⟶ U` is represented by a scheme flat over `V`, then `E` is
flat over `U`. -/
private theorem flat_of_representableBy_restriction {U V : Scheme.{u}} (p : V ⟶ U) [Flat p]
    [Surjective p] (F : (Over U)ᵒᵖ ⥤ Type u) {E : Over U} (e : F.RepresentableBy E)
    {E' : Over V} (e' : ((Over.map p).op ⋙ F).RepresentableBy E') (h : Flat E'.hom) :
    Flat E.hom := by
  let e'' : ((Over.map p).op ⋙ F).RepresentableBy ((Over.pullback p).obj E) :=
    { homEquiv := fun {T} => ((Over.mapPullbackAdj p).homEquiv T E).symm.trans e.homEquiv
      homEquiv_comp := fun {T T'} f g => by
        change e.homEquiv (((Over.mapPullbackAdj p).homEquiv T E).symm (f ≫ g)) = _
        rw [Adjunction.homEquiv_naturality_left_symm, e.homEquiv_comp]
        rfl }
  let i : E' ≅ (Over.pullback p).obj E := e'.uniqueUpToIso e''
  have hi : i.inv.left ≫ E'.hom = pullback.snd E.hom p := Over.w i.inv
  have hflat : Flat (pullback.snd E.hom p) := by
    rw [← hi]
    infer_instance
  exact MorphismProperty.of_pullback_snd_of_descendsAlong
    (Q := @Surjective ⊓ @Flat) ⟨inferInstance, inferInstance⟩ hflat

variable {S : Scheme.{u}}

/-- For a flat group scheme `G` over `S` acting on `P` with `P ⟶ S` an isomorphism, the action
graph `(g, p) ↦ (g p, p)` is flat. -/
private theorem flat_actionGraph (G P : Over S) [GrpObj G] [ModObj G P] [Flat G.hom]
    [IsIso P.hom] : Flat (CartesianMonoidalCategory.lift γ[G, P] (snd G P)).left := by
  have h₁ : Flat (snd G P).left :=
    MorphismProperty.of_isPullback (P := (@Flat : MorphismProperty Scheme.{u}))
      (IsPullback.of_hasPullback G.hom P.hom) inferInstance
  have h₂ : IsIso (snd P P).left := inferInstanceAs (IsIso (pullback.snd P.hom P.hom))
  have h : (CartesianMonoidalCategory.lift γ[G, P] (snd G P)).left ≫ (snd P P).left =
      (snd G P).left := by
    rw [← Over.comp_left, CartesianMonoidalCategory.lift_snd]
  have h₃ : Flat ((CartesianMonoidalCategory.lift γ[G, P] (snd G P)).left ≫
      (snd P P).left) := h.symm ▸ h₁
  exact (MorphismProperty.cancel_right_of_respectsIso (P := (@Flat : MorphismProperty Scheme.{u}))
    _ (snd P P).left).mp h₃

/-- Let `G` be a flat group scheme over `S` acting on `P` with `P ⟶ S` an isomorphism. Every
scheme that represents the sheaf of isomorphisms between two objects of `[P/G]` over `U` is flat
over `U`. -/
@[blueprint "quotient_slice_isom_flat"]
theorem quotientSlice_isom_isFlat (G P : Over S) [GrpObj G] [ModObj G P] [Flat G.hom]
    [IsIso P.hom] (U : Over S) (q₁ q₂ : QuotientStackObj G P U) (E : Over U.left)
    (e : yoneda.obj E ≅
      (Over.iteratedSliceBackward U).op ⋙ (quotientSlice G P).presheafHom q₁ q₂) :
    Flat E.hom := by
  let V : Over S := pullback q₁.π q₂.π
  let σ₁ : V ⟶ q₁.E := pullback.fst q₁.π q₂.π
  let σ₂ : V ⟶ q₂.E := pullback.snd q₁.π q₂.π
  let p : V ⟶ U := σ₁ ≫ q₁.π
  have hpb : IsPullback σ₁.left σ₂.left q₁.π.left q₂.π.left :=
    (IsPullback.of_hasPullback q₁.π q₂.π).map (Over.forget S)
  have hflat : Flat p.left := by
    have : Flat σ₁.left := MorphismProperty.of_isPullback hpb.flip q₂.isTorsor.isFlat
    have : Flat q₁.π.left := q₁.isTorsor.isFlat
    change Flat (σ₁.left ≫ q₁.π.left); infer_instance
  have hsurj : Surjective p.left := by
    have : Surjective σ₁.left := MorphismProperty.of_isPullback hpb.flip q₂.isTorsor.isSurjective
    have : Surjective q₁.π.left := q₁.isTorsor.isSurjective
    change Surjective (σ₁.left ≫ q₁.π.left); infer_instance
  obtain ⟨eV⟩ := quotientSlice_presheafHom_localRep G P U q₁ q₂ V σ₁ σ₂ p rfl
    pullback.condition.symm
  refine flat_of_representableBy_restriction p.left _ (Functor.representableByEquiv.symm e) eV ?_
  exact MorphismProperty.of_isPullback (P := (@Flat : MorphismProperty Scheme.{u}))
    (IsPullback.of_hasPullback (CartesianMonoidalCategory.lift γ[G, P] (snd G P)).left _)
    (flat_actionGraph G P)

end HodgeAtoms.Stack
