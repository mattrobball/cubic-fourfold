module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Mates

/-! The transpose under `L₂ ⊣ R₂` of the mate of a natural isomorphism. -/

public section

open CategoryTheory

namespace HodgeAtoms

universe u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄

/-- The `L₂ ⊣ R₂`-transpose of the composite of a map `G.map ξ`, the mate of
`β : G ⋙ L₂ ≅ L₁ ⋙ H` at `Y`, and `R₂.map Θ`, is `β` at `X`, followed by the image under `H`
of the `L₁ ⊣ R₁`-transpose of `ξ`, followed by `Θ`. -/
theorem mateTranspose_eq {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] {F : Type u₄} [Category.{v₄} F]
    {G : C ⥤ E} {H : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (β : G ⋙ L₂ ≅ L₁ ⋙ H)
    {X : C} {Y : D} {Y' : F} (ξ : X ⟶ R₁.obj Y) (Θ : H.obj Y ⟶ Y') :
    (adj₂.homEquiv (G.obj X) Y').symm
        (G.map ξ ≫ (mateEquiv adj₁ adj₂ β.hom).app Y ≫ R₂.map Θ) =
      β.hom.app X ≫ H.map ((adj₁.homEquiv X Y).symm ξ) ≫ Θ := by
  have hcounit : L₂.map (R₂.map Θ) ≫ adj₂.counit.app Y' =
      adj₂.counit.app (H.obj Y) ≫ Θ := by
    have := adj₂.counit.naturality Θ
    simpa only [Functor.comp_map, Functor.id_map] using this
  have hm := mateEquiv_counit adj₁ adj₂ β.hom Y
  have hβ := β.hom.naturality ξ
  have hξ : (adj₁.homEquiv X Y).symm ξ = L₁.map ξ ≫ adj₁.counit.app Y := rfl
  have key : (G ⋙ L₂).map ξ ≫ β.hom.app (R₁.obj Y) =
      β.hom.app X ≫ H.map (L₁.map ξ) := by
    rw [hβ, Functor.comp_map]
  have hL : (adj₂.homEquiv (G.obj X) Y').symm
        (G.map ξ ≫ (mateEquiv adj₁ adj₂ β.hom).app Y ≫ R₂.map Θ) =
      L₂.map (G.map ξ) ≫ L₂.map ((mateEquiv adj₁ adj₂ β.hom).app Y) ≫
        L₂.map (R₂.map Θ) ≫ adj₂.counit.app Y' := by
    show L₂.map (G.map ξ ≫ (mateEquiv adj₁ adj₂ β.hom).app Y ≫ R₂.map Θ) ≫
        adj₂.counit.app Y' = _
    simp only [Functor.map_comp, Category.assoc]
  rw [hL]
  calc L₂.map (G.map ξ) ≫ L₂.map ((mateEquiv adj₁ adj₂ β.hom).app Y) ≫
        L₂.map (R₂.map Θ) ≫ adj₂.counit.app Y'
      = L₂.map (G.map ξ) ≫ L₂.map ((mateEquiv adj₁ adj₂ β.hom).app Y) ≫
          (adj₂.counit.app (H.obj Y) ≫ Θ) := by rw [hcounit]
    _ = L₂.map (G.map ξ) ≫ ((β.hom.app (R₁.obj Y) ≫ H.map (adj₁.counit.app Y)) ≫ Θ) := by
        rw [← Category.assoc (L₂.map ((mateEquiv adj₁ adj₂ β.hom).app Y))
          (adj₂.counit.app (H.obj Y)) Θ, hm]
    _ = ((G ⋙ L₂).map ξ ≫ β.hom.app (R₁.obj Y)) ≫ (H.map (adj₁.counit.app Y) ≫ Θ) := by
        simp only [← Functor.comp_map, Category.assoc]
    _ = (β.hom.app X ≫ H.map (L₁.map ξ)) ≫ (H.map (adj₁.counit.app Y) ≫ Θ) := by rw [key]
    _ = β.hom.app X ≫ H.map (L₁.map ξ ≫ adj₁.counit.app Y) ≫ Θ := by
        rw [H.map_comp]
        simp only [Category.assoc]
    _ = β.hom.app X ≫ H.map ((adj₁.homEquiv X Y).symm ξ) ≫ Θ := by rw [← hξ]

end HodgeAtoms
