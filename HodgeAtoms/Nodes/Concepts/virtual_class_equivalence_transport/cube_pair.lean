module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_comp
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_congr

public section

open CategoryTheory Bicategory TauCeti.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Two maps of 2-fibre products, one over an isomorphism `p₂ ≅ pm` and one over `(τ, 𝟙 C, 𝟙 B)`,
form one `twoFiberProductCubeMap` over `τ`. -/
theorem exists_cubeMap_of_pair {D : Type*} [Category* D]
    {M₁ M₂ C B Z : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (p₁ : M₁ ⟶ B) (pm p₂ : M₂ ⟶ B) (q : C ⟶ B) (τ : M₂ ⟶ M₁)
    (e : τ ≫ p₁ ≅ pm ≫ 𝟙 B) (d : 𝟙 C ≫ q ≅ q ≫ 𝟙 B) (ep : p₂ ≅ pm)
    (F₁ : twoFiberProduct p₁ q ⟶ Z) (F₂ : twoFiberProduct p₂ q ⟶ Z)
    (h₀ : twoFiberProduct.lift pm q (twoFiberProduct.fst p₂ q) (twoFiberProduct.snd p₂ q)
        (whiskerLeftIso (twoFiberProduct.fst p₂ q) ep.symm ≪≫ twoFiberProduct.iso p₂ q) ≫
      twoFiberProductCubeMap p₁ q pm q τ (𝟙 C) (𝟙 B) e d ≫ F₁ ≅ F₂) :
    ∃ (c : C ⟶ C) (i : B ⟶ B) (E : τ ≫ p₁ ≅ p₂ ≫ i) (D' : c ≫ q ≅ q ≫ i),
      Nonempty (c ≅ 𝟙 C) ∧ Nonempty (i ≅ 𝟙 B) ∧
      Nonempty (twoFiberProductCubeMap p₁ q p₂ q τ c i E D' ≫ F₁ ≅ F₂) := by
  let e₁ : 𝟙 M₂ ≫ pm ≅ p₂ ≫ 𝟙 B := (λ_ pm) ≪≫ ep.symm ≪≫ (ρ_ p₂).symm
  let d₁ : 𝟙 C ≫ q ≅ q ≫ 𝟙 B := (λ_ q) ≪≫ (ρ_ q).symm
  let E₂ : (𝟙 M₂ ≫ τ) ≫ p₁ ≅ p₂ ≫ (𝟙 B ≫ 𝟙 B) :=
    (α_ (𝟙 M₂) τ p₁) ≪≫ whiskerLeftIso (𝟙 M₂) e ≪≫ (α_ (𝟙 M₂) pm (𝟙 B)).symm ≪≫
      whiskerRightIso e₁ (𝟙 B) ≪≫ (α_ p₂ (𝟙 B) (𝟙 B))
  let D₂ : (𝟙 C ≫ 𝟙 C) ≫ q ≅ q ≫ (𝟙 B ≫ 𝟙 B) :=
    (α_ (𝟙 C) (𝟙 C) q) ≪≫ whiskerLeftIso (𝟙 C) d ≪≫ (α_ (𝟙 C) q (𝟙 B)).symm ≪≫
      whiskerRightIso d₁ (𝟙 B) ≪≫ (α_ q (𝟙 B) (𝟙 B))
  let C₀ := twoFiberProductCubeMap p₁ q pm q τ (𝟙 C) (𝟙 B) e d
  let C₁ := twoFiberProductCubeMap pm q p₂ q (𝟙 M₂) (𝟙 C) (𝟙 B) e₁ d₁
  obtain ⟨a₀⟩ := twoFiberProduct_lift_iso_cubeMap pm p₂ q ep
  obtain ⟨a₂⟩ := twoFiberProductCubeMap_comp_iso p₁ q pm q p₂ q τ (𝟙 C) (𝟙 B) e d
    (𝟙 M₂) (𝟙 C) (𝟙 B) e₁ d₁
  obtain ⟨a₃⟩ := twoFiberProductCubeMap_congr_left p₁ q p₂ q (λ_ τ)
    (𝟙 C ≫ 𝟙 C) (𝟙 B ≫ 𝟙 B) E₂ D₂
  refine ⟨𝟙 C ≫ 𝟙 C, 𝟙 B ≫ 𝟙 B, whiskerRightIso (λ_ τ).symm p₁ ≪≫ E₂, D₂,
    ⟨λ_ (𝟙 C)⟩, ⟨λ_ (𝟙 B)⟩, ?_⟩
  exact ⟨whiskerRightIso a₃.symm F₁ ≪≫ whiskerRightIso a₂.symm F₁ ≪≫
    (α_ C₁ C₀ F₁) ≪≫ whiskerRightIso a₀.symm (C₀ ≫ F₁) ≪≫ h₀⟩

end HodgeAtoms.Stack
