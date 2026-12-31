module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Restrict
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.RelativeSmoothBaseChange

public section

open AlgebraicGeometry CategoryTheory Limits

namespace HodgeAtoms

universe u v w

/-- The fibre product over `V` of two base changes along `κ : V ⟶ X₀` is the base change of the
fibre product over `X₀`. -/
theorem isPullback_lift_of_isPullback {C : Type w} [Category.{v} C] [HasPullbacks C]
    {V X₀ X₁ X₂ Y₁ Y₂ P : C} {a₁ : Y₁ ⟶ X₁} {h₁ : Y₁ ⟶ V} {t₁ : X₁ ⟶ X₀} {κ : V ⟶ X₀}
    {a₂ : Y₂ ⟶ X₂} {h₂ : Y₂ ⟶ V} {t₂ : X₂ ⟶ X₀}
    (sq₁ : IsPullback a₁ h₁ t₁ κ) (sq₂ : IsPullback a₂ h₂ t₂ κ)
    {p₁ : P ⟶ Y₁} {p₂ : P ⟶ Y₂} (sqP : IsPullback p₁ p₂ h₁ h₂)
    (ρ : P ⟶ pullback t₁ t₂) (hρ₁ : ρ ≫ pullback.fst t₁ t₂ = p₁ ≫ a₁)
    (hρ₂ : ρ ≫ pullback.snd t₁ t₂ = p₂ ≫ a₂) :
    IsPullback ρ (p₁ ≫ h₁) (pullback.fst t₁ t₂ ≫ t₁) κ := by
  have hw : ρ ≫ pullback.fst t₁ t₂ ≫ t₁ = (p₁ ≫ h₁) ≫ κ := by
    rw [← Category.assoc, hρ₁, Category.assoc, sq₁.w, ← Category.assoc]
  refine IsPullback.mk' hw ?_ ?_
  · intro T φ φ' h h'
    have h1 : φ ≫ p₁ = φ' ≫ p₁ := by
      refine sq₁.hom_ext ?_ (by simpa using h')
      have := congrArg (· ≫ pullback.fst t₁ t₂) h
      simpa [hρ₁] using this
    refine sqP.hom_ext h1 (sq₂.hom_ext ?_ ?_)
    · have := congrArg (· ≫ pullback.snd t₁ t₂) h
      simpa [hρ₂] using this
    · have : (φ ≫ p₂) ≫ h₂ = (φ ≫ p₁) ≫ h₁ := by
        rw [Category.assoc, Category.assoc, sqP.w]
      have this' : (φ' ≫ p₂) ≫ h₂ = (φ' ≫ p₁) ≫ h₁ := by
        rw [Category.assoc, Category.assoc, sqP.w]
      rw [this, this', h1]
  · intro T x y hxy
    have hx₁ : (x ≫ pullback.fst t₁ t₂) ≫ t₁ = y ≫ κ := by rw [Category.assoc, hxy]
    have hx₂ : (x ≫ pullback.snd t₁ t₂) ≫ t₂ = y ≫ κ := by
      rw [Category.assoc, ← pullback.condition, hxy]
    let u₁ := sq₁.lift (x ≫ pullback.fst t₁ t₂) y hx₁
    let u₂ := sq₂.lift (x ≫ pullback.snd t₁ t₂) y hx₂
    have hu : u₁ ≫ h₁ = u₂ ≫ h₂ := by simp [u₁, u₂]
    let l := sqP.lift u₁ u₂ hu
    refine ⟨l, ?_, ?_⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, hρ₁, ← Category.assoc]
        simp [l, u₁]
      · rw [Category.assoc, hρ₂, ← Category.assoc]
        simp [l, u₂]
    · rw [← Category.assoc]
      simp [l, u₁]

/-- Over an open `P` of `R` that is smooth over `Q`, and over which `f₀` is the base change of
`f`, the normalization of `R` in `f₀` is the base change of the normalization of `Q` in `f`. -/
theorem exists_isPullback_fromNormalization_restrict
    {O R Q TQ : Scheme.{u}} (f₀ : O ⟶ R) [QuasiCompact f₀] [QuasiSeparated f₀] (P : R.Opens)
    (f : TQ ⟶ Q) [QuasiCompact f] [QuasiSeparated f] (ρ : P.toScheme ⟶ Q) [Smooth ρ]
    (κ : (f₀ ⁻¹ᵁ P).toScheme ⟶ TQ) (sq : IsPullback κ (f₀ ∣_ P) f ρ) :
    ∃ m : (f₀.fromNormalization ⁻¹ᵁ P).toScheme ⟶ f.normalization,
      IsPullback m (f₀.fromNormalization ∣_ P) f.fromNormalization ρ := by
  have sq₁ : IsPullback (f₀ ⁻¹ᵁ P).ι (f₀ ∣_ P) f₀ P.ι := (isPullback_morphismRestrict f₀ P).flip
  have h1 := Stacks.AlgebraicGeometry.isPullback_normalizationMap_of_smooth f₀ P.ι sq₁
  have h0 : IsPullback (f₀.fromNormalization ⁻¹ᵁ P).ι (f₀.fromNormalization ∣_ P)
      f₀.fromNormalization P.ι := (isPullback_morphismRestrict f₀.fromNormalization P).flip
  have h2 := Stacks.AlgebraicGeometry.isPullback_normalizationMap_of_smooth f ρ sq
  let e := h0.isoIsPullback _ _ h1
  have he : e.hom ≫ (f₀ ∣_ P).fromNormalization = f₀.fromNormalization ∣_ P :=
    h0.isoIsPullback_hom_snd _ _ h1
  have h3 : IsPullback e.hom (f₀.fromNormalization ∣_ P) (f₀ ∣_ P).fromNormalization (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [he, Category.comp_id]⟩
  have h4 := h3.paste_horiz h2
  rw [Category.id_comp] at h4
  exact ⟨_, h4⟩

end HodgeAtoms
