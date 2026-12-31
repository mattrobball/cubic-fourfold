module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.dualityTargetTransport
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.dualityTargetTransport.api

/-!
# Pasting of transported dual comparisons

`c : G₃ ⟶ G₁ ⋙ G₂` is a monoidal comparison of a pullback with a composite of two pullbacks.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace HodgeAtoms

variable {B B₁ B₂ : Type*} [Category* B] [Category* B₁] [Category* B₂]
  [MonoidalCategory B] [MonoidalCategory B₁] [MonoidalCategory B₂]
  [MonoidalClosed B] [MonoidalClosed B₁] [MonoidalClosed B₂]
  {G₁ : B ⥤ B₁} {G₂ : B₁ ⥤ B₂} {G₃ : B ⥤ B₂} [G₁.Monoidal] [G₂.Monoidal] [G₃.Monoidal]

/-- Transported dual comparisons paste, provided the identifications of the sources and the maps
of the targets do. -/
theorem dualityTargetTransport_paste (c : G₃ ⟶ G₁ ⋙ G₂) [NatTrans.IsMonoidal c]
    {P O : B} {P₁ O₁ : B₁} {P₂ O₂ : B₂}
    (p₁ : G₁.obj P ≅ P₁) (p₂ : G₂.obj P₁ ≅ P₂) (p₃ : G₃.obj P ≅ P₂)
    (hp : c.app P ≫ G₂.map p₁.hom ≫ p₂.hom = p₃.hom)
    (u₁ : G₁.obj O ⟶ O₁) (u₂ : G₂.obj O₁ ⟶ O₂) (u₃ : G₃.obj O ⟶ O₂)
    (hu : c.app O ≫ G₂.map u₁ ≫ u₂ = u₃) :
    c.app ((ihom P).obj O) ≫ G₂.map (dualityTargetTransport G₁ p₁ u₁) ≫
        dualityTargetTransport G₂ p₂ u₂ = dualityTargetTransport G₃ p₃ u₃ := by
  apply uncurry_injective
  rw [← cancel_epi (p₃.hom ▷ G₃.obj ((ihom P).obj O)), uncurry_dualityTargetTransport, ← hu]
  set d₁ := dualityTargetTransport G₁ p₁ u₁ with hd₁
  set d₂ := dualityTargetTransport G₂ p₂ u₂ with hd₂
  have hc : μ G₃ P ((ihom P).obj O) ≫ c.app (P ⊗ (ihom P).obj O) =
      (c.app P ⊗ₘ c.app ((ihom P).obj O)) ≫ μ G₂ (G₁.obj P) (G₁.obj ((ihom P).obj O)) ≫
        G₂.map (μ G₁ P ((ihom P).obj O)) := by
    simpa using NatTrans.IsMonoidal.tensor (τ := c) P ((ihom P).obj O)
  have hn : G₃.map ((ihom.ev P).app O) ≫ c.app O =
      c.app (P ⊗ (ihom P).obj O) ≫ G₂.map (G₁.map ((ihom.ev P).app O)) :=
    c.naturality ((ihom.ev P).app O)
  have h₁ : (p₁.hom ⊗ₘ d₁) ≫ (ihom.ev P₁).app O₁ =
      μ G₁ P ((ihom P).obj O) ≫ G₁.map ((ihom.ev P).app O) ≫ u₁ := by
    rw [tensorHom_def, Category.assoc, ← uncurry_eq, hd₁, uncurry_dualityTargetTransport]
  have h₂ : (p₂.hom ⊗ₘ d₂) ≫ (ihom.ev P₂).app O₂ =
      μ G₂ P₁ ((ihom P₁).obj O₁) ≫ G₂.map ((ihom.ev P₁).app O₁) ≫ u₂ := by
    rw [tensorHom_def, Category.assoc, ← uncurry_eq, hd₂, uncurry_dualityTargetTransport]
  calc
    _ = (p₃.hom ⊗ₘ (c.app ((ihom P).obj O) ≫ G₂.map d₁ ≫ d₂)) ≫ (ihom.ev P₂).app O₂ := by
        rw [uncurry_eq, tensorHom_def, Category.assoc]
    _ = (c.app P ⊗ₘ c.app ((ihom P).obj O)) ≫ (G₂.map p₁.hom ⊗ₘ G₂.map d₁) ≫
          (p₂.hom ⊗ₘ d₂) ≫ (ihom.ev P₂).app O₂ := by
        rw [← hp, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
        simp only [Category.assoc]
    _ = (c.app P ⊗ₘ c.app ((ihom P).obj O)) ≫ μ G₂ _ _ ≫ G₂.map (p₁.hom ⊗ₘ d₁) ≫
          G₂.map ((ihom.ev P₁).app O₁) ≫ u₂ := by
        rw [h₂, μ_natural_assoc]
    _ = (c.app P ⊗ₘ c.app ((ihom P).obj O)) ≫ μ G₂ _ _ ≫
          G₂.map (μ G₁ P ((ihom P).obj O)) ≫ G₂.map (G₁.map ((ihom.ev P).app O)) ≫
            G₂.map u₁ ≫ u₂ := by
        rw [← G₂.map_comp_assoc, h₁]
        simp only [Functor.map_comp, Category.assoc]
    _ = _ := by
        rw [reassoc_of% hn, reassoc_of% hc]

/-- Transports of a dual tensored with a coefficient paste, provided the identifications of the
dualized objects and the coefficient maps do. -/
theorem dualTensorTransport_paste (c : G₃ ⟶ G₁ ⋙ G₂) [NatTrans.IsMonoidal c]
    {A H : B} {A₁ H₁ : B₁} {A₂ H₂ : B₂}
    (a₁ : G₁.obj A ≅ A₁) (a₂ : G₂.obj A₁ ≅ A₂) (a₃ : G₃.obj A ≅ A₂)
    (ha : c.app A ≫ G₂.map a₁.hom ≫ a₂.hom = a₃.hom)
    (l₁ : G₁.obj H ⟶ H₁) (l₂ : G₂.obj H₁ ⟶ H₂) (l₃ : G₃.obj H ⟶ H₂)
    (hl : c.app H ≫ G₂.map l₁ ≫ l₂ = l₃) :
    c.app ((ihom A).obj (𝟙_ B) ⊗ H) ≫ G₂.map (dualTensorTransport G₁ a₁ l₁) ≫
        dualTensorTransport G₂ a₂ l₂ = dualTensorTransport G₃ a₃ l₃ := by
  have hη : c.app (𝟙_ B) ≫ G₂.map (η G₁) ≫ η G₂ = η G₃ := by
    have h := NatTrans.IsMonoidal.unit (τ := c)
    rw [← cancel_epi (ε G₃), reassoc_of% h]
    simp [← Functor.map_comp_assoc]
  have hδ : c.app ((ihom A).obj (𝟙_ B) ⊗ H) ≫ G₂.map (δ G₁ _ _) ≫ δ G₂ _ _ =
      δ G₃ _ _ ≫ (c.app ((ihom A).obj (𝟙_ B)) ⊗ₘ c.app H) := by
    have h := NatTrans.IsMonoidal.tensor (τ := c) ((ihom A).obj (𝟙_ B)) H
    rw [← cancel_epi (μ G₃ _ _), reassoc_of% h]
    simp [← Functor.map_comp_assoc]
  rw [dualTensorTransport_def, dualTensorTransport_def, dualTensorTransport_def,
    ← dualityTargetTransport_paste c a₁ a₂ a₃ ha (η G₁) (η G₂) (η G₃) hη, ← hl]
  simp only [Functor.map_comp, Category.assoc]
  rw [← δ_natural_assoc, reassoc_of% hδ, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]

end HodgeAtoms
