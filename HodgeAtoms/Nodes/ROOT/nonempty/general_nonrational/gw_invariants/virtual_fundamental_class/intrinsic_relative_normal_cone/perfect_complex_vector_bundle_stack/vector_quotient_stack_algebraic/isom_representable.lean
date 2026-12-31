module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.rigid_atlas.finite_diagonal.stable_map_slice_finite_isom
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_affine
import TauCeti.AlgebraicGeometry.Descent.Representable

/-!
# The sheaf of isomorphisms of two objects of `[P/G]` is an affine scheme over the base
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}}

/-- For `G` affine over `S` acting on `P` separated over `S`, the action graph
`(g, p) ↦ (g p, p)` is an affine morphism. -/
private theorem isAffineHom_actionGraph (G P : Over S) [GrpObj G] [ModObj G P]
    [IsAffineHom G.hom] [IsSeparated P.hom] :
    IsAffineHom (CartesianMonoidalCategory.lift γ[G, P] (snd G P)).left := by
  have keyA : ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) [IsAffineHom f],
      IsAffineHom (pullback.snd f g) := fun f g _ =>
    MorphismProperty.of_isPullback (P := (@IsAffineHom : MorphismProperty Scheme.{u}))
      (IsPullback.of_hasPullback f g) inferInstance
  have keyS : ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) [IsSeparated f],
      IsSeparated (pullback.snd f g) := fun f g _ =>
    MorphismProperty.of_isPullback (P := (@IsSeparated : MorphismProperty Scheme.{u}))
      (IsPullback.of_hasPullback f g) inferInstance
  have h₁ : IsAffineHom (snd G P).left := keyA G.hom P.hom
  have h₂ : IsSeparated (snd P P).left := keyS P.hom P.hom
  have h : (CartesianMonoidalCategory.lift γ[G, P] (snd G P)).left ≫ (snd P P).left =
      (snd G P).left := by
    rw [← Over.comp_left, CartesianMonoidalCategory.lift_snd]
  have : IsAffineHom ((CartesianMonoidalCategory.lift γ[G, P] (snd G P)).left ≫
      (snd P P).left) := h.symm ▸ h₁
  exact IsAffineHom.of_comp _ (snd P P).left

/-- For `G` affine over `S` acting on `P` separated over `S`, and two objects of `[P/G]` over `U`,
the sheaf of isomorphisms between them is represented by a scheme affine over `U`. -/
@[blueprint "quotient_slice_isom_affine_representable"]
theorem quotientSlice_isom_isAffineRepresentable (G P : Over S) [GrpObj G] [ModObj G P]
    [IsAffineHom G.hom] [IsSeparated P.hom] (U : Over S) (q₁ q₂ : QuotientStackObj G P U) :
    ∃ E : Over U.left, IsAffineHom E.hom ∧ Nonempty (yoneda.obj E ≅
      (Over.iteratedSliceBackward U).op ⋙ (quotientSlice G P).presheafHom q₁ q₂) := by
  have h₁aff : IsAffineHom q₁.π.left := by
    have := q₁.isTorsor
    exact fppfTorsor_isAffineHom (G := G) q₁.π
  have h₂aff : IsAffineHom q₂.π.left := by
    have := q₂.isTorsor
    exact fppfTorsor_isAffineHom (G := G) q₂.π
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
  have hlfp : LocallyOfFinitePresentation p.left := by
    have : LocallyOfFinitePresentation σ₁.left :=
      MorphismProperty.of_isPullback hpb.flip q₂.isTorsor.locallyOfFinitePresentation
    have : LocallyOfFinitePresentation q₁.π.left := q₁.isTorsor.locallyOfFinitePresentation
    change LocallyOfFinitePresentation (σ₁.left ≫ q₁.π.left); infer_instance
  have hqc : QuasiCompact p.left := by
    have : QuasiCompact σ₁.left :=
      MorphismProperty.of_isPullback (P := (@QuasiCompact : MorphismProperty Scheme.{u})) hpb.flip
        inferInstance
    change QuasiCompact (σ₁.left ≫ q₁.π.left); infer_instance
  have hsheaf : Presheaf.IsSheaf (Scheme.fppfTopology.over U.left)
      ((Over.iteratedSliceBackward U).op ⋙ (quotientSlice G P).presheafHom q₁ q₂) :=
    overOver_isSheaf U _ ((quotientSlice_isStack G P).toIsPrestack.isSheaf q₁ q₂)
  obtain ⟨eV⟩ := quotientSlice_presheafHom_localRep G P U q₁ q₂ V σ₁ σ₂ p rfl
    pullback.condition.symm
  let α := (CartesianMonoidalCategory.lift γ[G, P] (snd G P)).left
  let b := (CartesianMonoidalCategory.lift (σ₁ ≫ q₁.eps) (σ₂ ≫ q₂.eps)).left
  have hα : IsAffineHom α := isAffineHom_actionGraph G P
  have hloc : IsAffineHom (Over.mk (pullback.snd α b)).hom :=
    MorphismProperty.of_isPullback (P := (@IsAffineHom : MorphismProperty Scheme.{u}))
      (IsPullback.of_hasPullback α b) hα
  obtain ⟨X₀, hX₀, ⟨e₀⟩⟩ :=
    p.left.exists_isAffineHom_nonempty_representableBy ⟨_, hsheaf⟩ eV
  exact ⟨X₀, hX₀, ⟨e₀.toIso⟩⟩

end HodgeAtoms.Stack
