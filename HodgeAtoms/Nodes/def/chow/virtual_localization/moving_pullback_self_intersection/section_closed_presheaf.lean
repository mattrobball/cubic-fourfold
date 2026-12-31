module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom.api
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Equalizers of sections of a separated presheaf morphism

For a presheaf `F` of sets on schemes, a morphism `q : F ⟶ h_T` to a representable presheaf
whose diagonal is a closed immersion of presheaves (`IsSeparatedHom q`), and two sections
`u₁ u₂ : h_T ⟶ F` of `q` (up to `q`, i.e. `u₁ ≫ q = u₂ ≫ q`), the equalizer of `u₁` and `u₂`
is a closed subscheme of `T` and an algebraic space: it is the base change of the diagonal
of `q` along `pullback.lift u₁ u₂`.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The equalizer of two sections of `q : F ⟶ h_T` is the pullback of the diagonal of `q` along
the pair `(u₁, u₂)`. -/
theorem equalizer_iso_pullback_diagonal {F : SchemePresheaf.{u}} {T : Scheme.{u}}
    (q : F ⟶ yoneda.obj T) (u₁ u₂ : yoneda.obj T ⟶ F) (h : u₁ ≫ q = u₂ ≫ q) :
    let w : yoneda.obj T ⟶ pullback q q := pullback.lift u₁ u₂ h
    ∃ e : equalizer u₁ u₂ ≅ pullback (pullback.diagonal q) w,
      e.hom ≫ pullback.snd (pullback.diagonal q) w = equalizer.ι u₁ u₂ := by
  intro w
  have hw₁ : w ≫ pullback.fst q q = u₁ := pullback.lift_fst _ _ _
  have hw₂ : w ≫ pullback.snd q q = u₂ := pullback.lift_snd _ _ _
  have hm : (equalizer.ι u₁ u₂ ≫ u₁) ≫ pullback.diagonal q = equalizer.ι u₁ u₂ ≫ w := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id, Category.assoc, hw₁]
    · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id, Category.assoc, hw₂,
        equalizer.condition u₁ u₂]
  let φ : equalizer u₁ u₂ ⟶ pullback (pullback.diagonal q) w :=
    pullback.lift (equalizer.ι u₁ u₂ ≫ u₁) (equalizer.ι u₁ u₂) hm
  have hφ₁ : φ ≫ pullback.fst (pullback.diagonal q) w = equalizer.ι u₁ u₂ ≫ u₁ :=
    pullback.lift_fst _ _ _
  have hφ₂ : φ ≫ pullback.snd (pullback.diagonal q) w = equalizer.ι u₁ u₂ :=
    pullback.lift_snd _ _ _
  have hfork : pullback.snd (pullback.diagonal q) w ≫ u₁ =
      pullback.snd (pullback.diagonal q) w ≫ u₂ := by
    rw [← hw₁, ← hw₂, ← Category.assoc, ← Category.assoc, ← pullback.condition,
      Category.assoc, Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd]
  let ψ : pullback (pullback.diagonal q) w ⟶ equalizer u₁ u₂ :=
    equalizer.lift (pullback.snd (pullback.diagonal q) w) hfork
  have hψ : ψ ≫ equalizer.ι u₁ u₂ = pullback.snd (pullback.diagonal q) w :=
    equalizer.lift_ι _ _
  have hfst_eq : pullback.fst (pullback.diagonal q) w =
      pullback.snd (pullback.diagonal q) w ≫ u₁ := by
    calc pullback.fst (pullback.diagonal q) w
        = pullback.fst (pullback.diagonal q) w ≫ 𝟙 F := (Category.comp_id _).symm
      _ = pullback.fst (pullback.diagonal q) w ≫ (pullback.diagonal q ≫ pullback.fst q q) := by
            rw [pullback.diagonal_fst]
      _ = (pullback.fst (pullback.diagonal q) w ≫ pullback.diagonal q) ≫ pullback.fst q q := by
            rw [Category.assoc]
      _ = (pullback.snd (pullback.diagonal q) w ≫ w) ≫ pullback.fst q q := by
            rw [pullback.condition]
      _ = pullback.snd (pullback.diagonal q) w ≫ u₁ := by rw [Category.assoc, hw₁]
  have hφψ : φ ≫ ψ = 𝟙 (equalizer u₁ u₂) := by
    apply equalizer.hom_ext
    rw [Category.assoc, hψ, hφ₂, Category.id_comp]
  have hψφ : ψ ≫ φ = 𝟙 (pullback (pullback.diagonal q) w) := by
    apply pullback.hom_ext
    · rw [Category.assoc, hφ₁, ← Category.assoc, hψ, hfst_eq, Category.id_comp]
    · rw [Category.assoc, hφ₂, hψ, Category.id_comp]
  exact ⟨⟨φ, ψ, hφψ, hψφ⟩, hφ₂⟩

/-- The equalizer of two sections of `q : F ⟶ h_T` with `IsSeparatedHom q` is a closed
immersion of presheaves. -/
theorem isClosedImmersion_equalizer_ι_of_isSeparatedHom {F : SchemePresheaf.{u}}
    {T : Scheme.{u}} (q : F ⟶ yoneda.obj T) (hq : IsSeparatedHom q)
    (u₁ u₂ : yoneda.obj T ⟶ F) (h : u₁ ≫ q = u₂ ≫ q) :
    MorphismProperty.presheaf @IsClosedImmersion (equalizer.ι u₁ u₂) := by
  let P := MorphismProperty.presheaf @IsClosedImmersion
  have : MorphismProperty.RespectsIso P := MorphismProperty.relative_respectsIso _
  have : MorphismProperty.IsStableUnderBaseChange P :=
    MorphismProperty.relative_isStableUnderBaseChange (@AlgebraicGeometry.IsClosedImmersion.{u})
  have hd : P (pullback.diagonal q) := hq
  let w : yoneda.obj T ⟶ pullback q q := pullback.lift u₁ u₂ h
  obtain ⟨e, he⟩ := equalizer_iso_pullback_diagonal q u₁ u₂ h
  have hps : P (pullback.snd (pullback.diagonal q) w) :=
    MorphismProperty.pullback_snd (pullback.diagonal q) w hd
  let i : Arrow.mk (equalizer.ι u₁ u₂) ≅ Arrow.mk (pullback.snd (pullback.diagonal q) w) :=
    Arrow.isoMk e (Iso.refl (yoneda.obj T)) (by
      change e.hom ≫ pullback.snd (pullback.diagonal q) (pullback.lift u₁ u₂ h) =
        equalizer.ι u₁ u₂ ≫ 𝟙 (yoneda.obj T)
      rw [he, Category.comp_id])
  exact (MorphismProperty.arrow_mk_iso_iff P i).mpr hps

/-- The equalizer of two sections of `q : F ⟶ h_T` with `IsSeparatedHom q` is an algebraic
space. -/
theorem isAlgebraicSpace_equalizer_of_isSeparatedHom {F : SchemePresheaf.{u}}
    {T : Scheme.{u}} (q : F ⟶ yoneda.obj T) (hq : IsSeparatedHom q)
    (u₁ u₂ : yoneda.obj T ⟶ F) (h : u₁ ≫ q = u₂ ≫ q) :
    IsAlgebraicSpace (equalizer u₁ u₂) := by
  have hd : MorphismProperty.presheaf @IsClosedImmersion (pullback.diagonal q) := hq
  have hrep : yoneda.relativelyRepresentable (pullback.diagonal q) := hd.1
  let w : yoneda.obj T ⟶ pullback q q := pullback.lift u₁ u₂ h
  obtain ⟨b, snd, fst, hpb⟩ := hrep w
  obtain ⟨e, _⟩ := equalizer_iso_pullback_diagonal q u₁ u₂ h
  exact (IsAlgebraicSpace.yoneda_obj b).of_iso (hpb.isoPullback ≪≫ e.symm)

end HodgeAtoms.Stack
