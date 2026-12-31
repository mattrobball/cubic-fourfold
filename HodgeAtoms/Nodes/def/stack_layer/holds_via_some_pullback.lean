module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! # A property read on an étale presentation passes to fibre products over a scheme -/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry MorphismProperty TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Let `P` be stable under base change and composition. If `q₁ : W₁ ⟶ h_T` and `q₂ : W₂ ⟶ h_T`
have `P` on some étale presentation, then so does the projection `W₁ ×_(h_T) W₂ ⟶ h_T`
(for any fibre product square). -/
@[blueprint "holds_via_some_pullback"]
theorem holdsViaSome_of_isPullback {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] [P.IsStableUnderComposition] {T : Scheme.{u}}
    {W W₁ W₂ : SchemePresheaf.{u}} {q₁ : W₁ ⟶ yoneda.obj T} {q₂ : W₂ ⟶ yoneda.obj T}
    {p₁ : W ⟶ W₁} {p₂ : W ⟶ W₂} (h : IsPullback p₁ p₂ q₁ q₂)
    (h₁ : HoldsViaSome P q₁) (h₂ : HoldsViaSome P q₂) : HoldsViaSome P (p₁ ≫ q₁) := by
  obtain ⟨π₁, hπ₁⟩ := h₁
  obtain ⟨π₂, hπ₂⟩ := h₂
  set u₁ : π₁.U ⟶ T := yoneda.preimage (π₁.a ≫ q₁) with hu₁
  set u₂ : π₂.U ⟶ T := yoneda.preimage (π₂.a ≫ q₂) with hu₂
  have e₁ : yoneda.map u₁ = π₁.a ≫ q₁ := by simp [u₁]
  have e₂ : yoneda.map u₂ = π₂.a ≫ q₂ := by simp [u₂]
  -- the scheme `U₁ ×_T U₂` and its map to `W`
  let s : yoneda.obj (pullback u₁ u₂) ⟶ W :=
    h.lift (yoneda.map (pullback.fst u₁ u₂) ≫ π₁.a) (yoneda.map (pullback.snd u₁ u₂) ≫ π₂.a)
      (by simp only [Category.assoc, ← e₁, ← e₂, ← Functor.map_comp, pullback.condition])
  let m : pullback (π₁.a ≫ q₁) (π₂.a ≫ q₂) ⟶ pullback q₁ q₂ :=
    pullback.map (π₁.a ≫ q₁) (π₂.a ≫ q₂) q₁ q₂ π₁.a π₂.a (𝟙 _) (by simp) (by simp)
  let isoY : yoneda.obj (pullback u₁ u₂) ≅ pullback (π₁.a ≫ q₁) (π₂.a ≫ q₂) :=
    PreservesPullback.iso yoneda u₁ u₂ ≪≫ pullback.congrHom e₁ e₂
  have hsm : s ≫ h.isoPullback.hom = isoY.hom ≫ m := by
    apply pullback.hom_ext <;> simp [s, isoY, m]
  have key : ∀ (Q : MorphismProperty Scheme.{u}) [Q.IsStableUnderComposition]
      [Q.IsStableUnderBaseChange], MorphismProperty.presheaf Q π₁.a →
      MorphismProperty.presheaf Q π₂.a → MorphismProperty.presheaf Q s := by
    intro Q _ _ hQa hQb
    have : (MorphismProperty.presheaf Q).IsStableUnderBaseChange :=
      relative_isStableUnderBaseChange Q
    rw [← (MorphismProperty.presheaf Q).cancel_right_of_respectsIso s h.isoPullback.hom, hsm,
      (MorphismProperty.presheaf Q).cancel_left_of_respectsIso]
    exact (MorphismProperty.presheaf Q).pullbackMap hQa hQb rfl rfl
  have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have hs : EtaleAtlas s :=
    ⟨key @Etale π₁.isEtaleAtlas.etale π₂.isEtaleAtlas.etale,
      key @Surjective π₁.isEtaleAtlas.surjective π₂.isEtaleAtlas.surjective⟩
  refine ⟨⟨pullback u₁ u₂, s, hs⟩, ?_⟩
  have : yoneda.preimage (s ≫ p₁ ≫ q₁) = pullback.fst u₁ u₂ ≫ u₁ := by
    apply yoneda.map_injective
    simp [s, e₁]
  simp only [this]
  exact P.comp_mem _ _ (P.pullback_fst _ _ hπ₂) hπ₁
end HodgeAtoms.Stack
