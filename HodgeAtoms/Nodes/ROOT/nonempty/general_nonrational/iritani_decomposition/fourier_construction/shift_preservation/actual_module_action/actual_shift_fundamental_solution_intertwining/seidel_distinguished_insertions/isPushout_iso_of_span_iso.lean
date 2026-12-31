module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

public section

open CategoryTheory Limits

namespace HodgeAtoms

universe v u

/-- Two pushouts of spans that are isomorphic (the apex and the first leg are identified by
 isomorphisms fixing the second leg) are isomorphic, with the leg maps compatible with the
 isomorphism of spans, and with the inverse leg maps compatible as well. In a category of
 schemes over a base, the induced isomorphism is over the base whenever the two pushout
 squares are over the base. -/
theorem isPushout_iso_of_span_iso {C : Type u} [Category.{v} C] {Z X₀ X₁ Y P₀ P₁ : C}
    {f : Z ⟶ X₀} {g : Z ⟶ Y} {f' : Z ⟶ X₁} {g' : Z ⟶ Y}
    {inl₀ : X₀ ⟶ P₀} {inr₀ : Y ⟶ P₀} {inl₁ : X₁ ⟶ P₁} {inr₁ : Y ⟶ P₁}
    (h₀ : IsPushout f g inl₀ inr₀) (h₁ : IsPushout f' g' inl₁ inr₁)
    (eX : X₀ ≅ X₁) (hZ : f ≫ eX.hom = f') (hY : g = g') :
    ∃ eP : P₀ ≅ P₁,
      inl₀ ≫ eP.hom = eX.hom ≫ inl₁ ∧ inr₀ ≫ eP.hom = inr₁ ∧
        inl₁ ≫ eP.inv = eX.inv ≫ inl₀ ∧ inr₁ ≫ eP.inv = inr₀ := by
  subst hY
  have hf : f = f' ≫ eX.inv := by
    rw [← hZ, Category.assoc, eX.hom_inv_id, Category.comp_id]
  -- the forward map is induced by the two legs
  have huw : f ≫ (eX.hom ≫ inl₁) = g ≫ inr₁ := by
    rw [← Category.assoc, hZ, h₁.w]
  let w := h₀.desc (eX.hom ≫ inl₁) inr₁ huw
  have hw₁ : inl₀ ≫ w = eX.hom ≫ inl₁ := h₀.inl_desc _ _ huw
  have hw₂ : inr₀ ≫ w = inr₁ := h₀.inr_desc _ _ huw
  -- the backward map is induced by the two legs
  have hzw : f' ≫ (eX.inv ≫ inl₀) = g ≫ inr₀ := by
    have h₀w : f ≫ inl₀ = g ≫ inr₀ := h₀.w
    rw [hf, Category.assoc] at h₀w
    exact h₀w
  let z := h₁.desc (eX.inv ≫ inl₀) inr₀ hzw
  have hz₁ : inl₁ ≫ z = eX.inv ≫ inl₀ := h₁.inl_desc _ _ hzw
  have hz₂ : inr₁ ≫ z = inr₀ := h₁.inr_desc _ _ hzw
  have hback : w ≫ z = 𝟙 P₀ := by
    apply h₀.hom_ext
    · rw [← Category.assoc, hw₁, Category.assoc, hz₁, ← Category.assoc, eX.hom_inv_id,
        Category.id_comp, Category.comp_id]
    · rw [← Category.assoc, hw₂, hz₂, Category.comp_id]
  have hwz : z ≫ w = 𝟙 P₁ := by
    apply h₁.hom_ext
    · rw [← Category.assoc, hz₁, Category.assoc, hw₁, ← Category.assoc, eX.inv_hom_id,
        Category.id_comp, Category.comp_id]
    · rw [← Category.assoc, hz₂, hw₂, Category.comp_id]
  exact ⟨{ hom := w, inv := z, hom_inv_id := hback, inv_hom_id := hwz },
    hw₁, hw₂, hz₁, hz₂⟩

end HodgeAtoms
