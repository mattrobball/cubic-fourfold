module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Functor

public section

open CategoryTheory
open scoped MonoidalCategory

namespace HodgeAtoms

/-- Let `aF : A ≅ A'`, `aL : B ≅ B'` and `c : E ≅ A' ⊗ B'`. If a subobject `i` of `E ≅ A ⊗ B` is
the subobject `i'` of `A` tensored with `B`, then the subobject `i` of `E ≅ A' ⊗ B'` is the
subobject `i'` of `A ≅ A'` tensored with `B'`. -/
theorem exists_tensorIso_of_comparison {C : Type*} [Category C] [MonoidalCategory C]
    {A A' B B' E Λ Λ' : C} (aF : A ≅ A') (aL : B ≅ B') (c : E ≅ A' ⊗ B') (i : Λ ⟶ E)
    (i' : Λ' ⟶ A) (h : ∃ k : Λ ≅ Λ' ⊗ B, i ≫ (c ≪≫ (aF.symm ⊗ᵢ aL.symm)).hom = k.hom ≫ i' ▷ B) :
    ∃ k : Λ ≅ Λ' ⊗ B', i ≫ c.hom = k.hom ≫ (i' ≫ aF.hom) ▷ B' := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k ≪≫ MonoidalCategory.whiskerLeftIso Λ' aL, ?_⟩
  have h₁ : i ≫ c.hom = (i ≫ (c ≪≫ (aF.symm ⊗ᵢ aL.symm)).hom) ≫ (aF.hom ⊗ₘ aL.hom) := by
    simp only [Iso.trans_hom, MonoidalCategory.tensorIso_hom, Iso.symm_hom, Category.assoc,
      MonoidalCategory.tensorHom_comp_tensorHom, Iso.inv_hom_id, MonoidalCategory.id_tensorHom_id,
      Category.comp_id]
  rw [h₁, hk]
  simp only [Iso.trans_hom, MonoidalCategory.whiskerLeftIso_hom, Category.assoc,
    MonoidalCategory.comp_whiskerRight, MonoidalCategory.tensorHom_def',
    ← MonoidalCategory.whisker_exchange_assoc]

/-- Let `P` be a monoidal functor, let `i : Λ ⟶ M ⊗ L` be the subobject `i' : Λ' ⟶ M` tensored
with `L`, and let `i₁`, `i₁'` be such subobjects of `M₁ ⊗ L₁` and `M₁`. If the comparisons of
`P(Λ)` with `Λ₁` and of `P(Λ')` with `Λ₁'` are compatible with the inclusions, then they are
compatible with the identifications `Λ ≅ Λ' ⊗ L` and `Λ₁ ≅ Λ₁' ⊗ L₁`. -/
theorem tensorIso_transition {C D : Type*} [Category C] [MonoidalCategory C] [Category D]
    [MonoidalCategory D] (P : C ⥤ D) [P.Monoidal] {Λ Λ' M L : C} {Λ₁ Λ₁' M₁ L₁ : D}
    (i : Λ ⟶ M ⊗ L) (i' : Λ' ⟶ M) (k : Λ ≅ Λ' ⊗ L) (hk : i = k.hom ≫ i' ▷ L)
    (i₁ : Λ₁ ⟶ M₁ ⊗ L₁) (i₁' : Λ₁' ⟶ M₁) (k₁ : Λ₁ ≅ Λ₁' ⊗ L₁) (hk₁ : i₁ = k₁.hom ≫ i₁' ▷ L₁)
    [Mono i₁] (tΛ : P.obj Λ ≅ Λ₁) (tΛ' : P.obj Λ' ≅ Λ₁') (tM : P.obj M ≅ M₁) (tL : P.obj L ≅ L₁)
    (h : tΛ.hom ≫ i₁ =
      P.map i ≫ ((Functor.Monoidal.μIso P M L).symm ≪≫ (tM ⊗ᵢ tL)).hom)
    (h' : tΛ'.hom ≫ i₁' = P.map i' ≫ tM.hom) :
    P.mapIso k ≪≫ (Functor.Monoidal.μIso P Λ' L).symm ≪≫ (tΛ' ⊗ᵢ tL) = tΛ ≪≫ k₁ := by
  have h₂ : i₁' ▷ L₁ = k₁.inv ≫ i₁ := by rw [hk₁, Iso.inv_hom_id_assoc]
  have : Mono (i₁' ▷ L₁) := by rw [h₂]; exact mono_comp _ _
  apply Iso.ext
  apply (cancel_mono (i₁' ▷ L₁)).mp
  have hδ : Functor.OplaxMonoidal.δ P Λ' L ≫ P.map i' ▷ P.obj L =
      P.map (i' ▷ L) ≫ Functor.OplaxMonoidal.δ P M L :=
    Functor.OplaxMonoidal.δ_natural_left P i' L
  have h₃ : (tΛ'.hom ⊗ₘ tL.hom) ≫ i₁' ▷ L₁ = P.map i' ▷ P.obj L ≫ (tM.hom ⊗ₘ tL.hom) := by
    rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id,
      MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, h',
      Category.comp_id, Category.id_comp]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
    MonoidalCategory.tensorIso_hom, Category.assoc] at h ⊢
  rw [h₃, reassoc_of% hδ, ← hk₁, h, hk, Functor.map_comp, Category.assoc]

end HodgeAtoms
