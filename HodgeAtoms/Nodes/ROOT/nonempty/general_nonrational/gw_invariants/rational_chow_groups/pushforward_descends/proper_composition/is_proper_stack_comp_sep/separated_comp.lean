module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Limits

/-! # Separatedness of a composite from separated base changes -/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- If every base change of `φ : X ⟶ Y` along a morphism from a representable presheaf `h_Z`
is separated (`IsSeparatedHom`), then the diagonal of `φ` is a closed immersion of presheaves. -/
theorem isClosedImmersion_diagonal_of_pullbacks {X Y : SchemePresheaf.{u}} (φ : X ⟶ Y)
    (hφ : ∀ (Z : Scheme.{u}) (z : yoneda.obj Z ⟶ Y),
      ∃ (W : SchemePresheaf.{u}) (k : W ⟶ X) (q : W ⟶ yoneda.obj Z),
        IsPullback k q φ z ∧ IsSeparatedHom q) :
    (MorphismProperty.presheaf @IsClosedImmersion.{u}).diagonal φ := by
  change MorphismProperty.presheaf @IsClosedImmersion.{u} (pullback.diagonal φ)
  have : MorphismProperty.RespectsIso @IsClosedImmersion.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  refine MorphismProperty.relative.of_exists fun Z w => ?_
  let z : yoneda.obj Z ⟶ Y := w ≫ pullback.fst φ φ ≫ φ
  obtain ⟨W, k, q, hpb, hsep⟩ := hφ Z z
  let kk : pullback q q ⟶ pullback φ φ :=
    pullback.lift (pullback.fst q q ≫ k) (pullback.snd q q ≫ k) (by
      rw [Category.assoc, Category.assoc, hpb.w, ← Category.assoc, pullback.condition,
        Category.assoc])
  have hcomm : k ≫ pullback.diagonal φ = pullback.diagonal q ≫ kk := by
    apply pullback.hom_ext <;> simp [kk]
  have hpbΔ : IsPullback k (pullback.diagonal q) (pullback.diagonal φ) kk := by
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hcomm (fun s => s.snd ≫ pullback.fst q q)
      (fun s => ?_) (fun s => ?_) (fun s m _ hm₂ => ?_))
    · have h1 := congrArg (· ≫ pullback.fst φ φ) s.condition
      simpa [kk, Category.assoc] using h1.symm
    · have h1 : (s.snd ≫ pullback.fst q q) ≫ k = s.fst := by
        have h := congrArg (· ≫ pullback.fst φ φ) s.condition
        simpa [kk, Category.assoc] using h.symm
      have h2 : (s.snd ≫ pullback.snd q q) ≫ k = s.fst := by
        have h := congrArg (· ≫ pullback.snd φ φ) s.condition
        simpa [kk, Category.assoc] using h.symm
      have hq : (s.snd ≫ pullback.fst q q) ≫ q = (s.snd ≫ pullback.snd q q) ≫ q := by
        simp only [Category.assoc, pullback.condition]
      have heq : s.snd ≫ pullback.fst q q = s.snd ≫ pullback.snd q q :=
        hpb.hom_ext (h1.trans h2.symm) hq
      apply pullback.hom_ext
      · simp
      · simpa using heq
    · have h := congrArg (· ≫ pullback.fst q q) hm₂
      simpa [Category.assoc] using h
  let w₁ : yoneda.obj Z ⟶ W :=
    hpb.lift (w ≫ pullback.fst φ φ) (𝟙 (yoneda.obj Z)) (by simp [z])
  let w₂ : yoneda.obj Z ⟶ W :=
    hpb.lift (w ≫ pullback.snd φ φ) (𝟙 (yoneda.obj Z)) (by
      simp [z, Category.assoc, ← pullback.condition])
  let w' : yoneda.obj Z ⟶ pullback q q :=
    pullback.lift w₁ w₂ (by simp [w₁, w₂])
  have hw' : w' ≫ kk = w := by
    apply pullback.hom_ext
    · simp [w', kk, w₁]
    · simp [w', kk, w₂]
  have hsep' : MorphismProperty.presheaf @IsClosedImmersion.{u} (pullback.diagonal q) := hsep
  refine ⟨hsep'.rep.pullback w', hsep'.rep.fst w' ≫ k, hsep'.rep.snd w', ?_, hsep'.property_snd w'⟩
  have hpaste := (hsep'.rep.isPullback w').paste_horiz hpbΔ
  rwa [hw'] at hpaste

/-- If `r : Y ⟶ h_T` is separated and every base change of `φ : X ⟶ Y` along a morphism from a
representable presheaf `h_Z` is separated, then `φ ≫ r` is separated. -/
theorem isSeparatedHom_comp_of_pullbacks {X Y : SchemePresheaf.{u}} {T : Scheme.{u}}
    (φ : X ⟶ Y) (r : Y ⟶ yoneda.obj T)
    (hφ : ∀ (Z : Scheme.{u}) (z : yoneda.obj Z ⟶ Y),
      ∃ (W : SchemePresheaf.{u}) (k : W ⟶ X) (q : W ⟶ yoneda.obj Z),
        IsPullback k q φ z ∧ IsSeparatedHom q)
    (hr : IsSeparatedHom r) : IsSeparatedHom (φ ≫ r) := by
  have : MorphismProperty.IsStableUnderComposition @IsClosedImmersion.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : MorphismProperty.IsStableUnderComposition
      (MorphismProperty.presheaf @IsClosedImmersion.{u}) :=
    MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @IsClosedImmersion.{u})
  have : MorphismProperty.RespectsIso (MorphismProperty.presheaf @IsClosedImmersion.{u}) :=
    MorphismProperty.relative_respectsIso (P := @IsClosedImmersion.{u}) (F := yoneda)
  have : MorphismProperty.IsStableUnderBaseChange
      (MorphismProperty.presheaf @IsClosedImmersion.{u}) :=
    MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) (P := @IsClosedImmersion.{u})
  have hdiagφ : (MorphismProperty.presheaf @IsClosedImmersion.{u}).diagonal φ :=
    isClosedImmersion_diagonal_of_pullbacks φ hφ
  have hdiagR : (MorphismProperty.presheaf @IsClosedImmersion.{u}).diagonal r := hr
  exact MorphismProperty.comp_mem _ φ r hdiagφ hdiagR

end HodgeAtoms.Stack
