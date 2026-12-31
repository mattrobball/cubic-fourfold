module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SectionCycle
public import StacksFrontier.AlgebraicGeometry.Perfect.BaseChangeFour.ClosedImmersionBaseChangeOffImage

public section

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace HodgeAtoms

universe u

/-- The complement of the image of a section pulls back to the complement of the image of the
pulled-back section. -/
theorem preimage_complement_range_section
    (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    (A₁ : Subalgebra R A) (hA₁ : A₁.FG)
    (A₂ : Subalgebra R A) (hA₂ : A₂.FG) (hle : A₁ ≤ A₂)
    (Y : Scheme.{u}) (πY : Y ⟶ Spec (.of A₁))
    (p : Spec (.of A₁) ⟶ Y) (hp : p ≫ πY = 𝟙 (Spec (.of A₁)))
    (U : Y.Opens) (hU : (U : Set Y) = (Set.range p : Set Y)ᶜ) :
    let φ : Spec (.of A₂) ⟶ Spec (.of A₁) :=
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom)
    let Y₂ := pullback πY φ
    let p₂ : Spec (.of A₂) ⟶ Y₂ :=
      pullback.lift (φ ≫ p) (𝟙 (Spec (.of A₂)))
        (by simp only [Category.assoc, Category.id_comp, Category.comp_id, hp])
    ((pullback.fst πY φ) ⁻¹ᵁ U : Set Y₂) = (Set.range p₂ : Set Y₂)ᶜ := by
  intro φ Y₂ p₂
  let sq : IsPullback (pullback.fst πY φ) (pullback.snd πY φ) πY φ :=
    IsPullback.of_hasPullback πY φ
  have hsq : IsPullback p₂ φ (pullback.fst πY φ) p :=
    Stacks.Chow.isPullback_section (f := πY) (g := φ)
      (a := pullback.fst πY φ) (p := pullback.snd πY φ) sq
      hp (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _)
  have hrange : Set.range (p₂ : Spec (.of A₂) → Y₂) =
      (pullback.fst πY φ : Y₂ → Y) ⁻¹' Set.range (p : Spec (.of A₁) → Y) :=
    Stacks.Cohomology.ClosedImmersionBaseChange.range_eq_preimage_range_of_isPullback hsq
  calc ((pullback.fst πY φ) ⁻¹ᵁ U : Set Y₂)
      = (pullback.fst πY φ).base ⁻¹' (U : Set Y) := rfl
    _ = (pullback.fst πY φ).base ⁻¹' (Set.range (p : Spec (.of A₁) → Y))ᶜ := by rw [hU]
    _ = ((pullback.fst πY φ).base ⁻¹' Set.range (p : Spec (.of A₁) → Y))ᶜ := Set.preimage_compl
    _ = (Set.range (p₂ : Spec (.of A₂) → Y₂))ᶜ := by rw [hrange]

end HodgeAtoms
