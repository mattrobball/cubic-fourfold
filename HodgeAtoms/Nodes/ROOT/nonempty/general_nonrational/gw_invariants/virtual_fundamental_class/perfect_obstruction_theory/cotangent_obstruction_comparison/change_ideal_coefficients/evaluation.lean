module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Functor

public section

namespace HodgeAtoms.Stack

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

/-- Naturality in the last tensor factor of a pairing transported through
two lax monoidal functors. -/
theorem tensorEvaluation_naturality_two_functors
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    (F : C ⥤ D) (G : D ⥤ E) [F.LaxMonoidal] [G.LaxMonoidal]
    {A B : C} (ev : A ⊗ B ⟶ 𝟙_ C) {J K : C} (v : J ⟶ K) :
    let pair (X : C) := (α_ A B X).inv ≫ ev ▷ X ≫ (λ_ X).hom
    let mid (X : C) := μ F A (B ⊗ X) ≫ F.map (pair X)
    let out (X : C) := μ G (F.obj A) (F.obj (B ⊗ X)) ≫ G.map (mid X)
    (𝟙 (G.obj (F.obj A)) ⊗ₘ G.map (F.map (𝟙 B ⊗ₘ v))) ≫ out K =
      out J ≫ G.map (F.map v) := by
  intro pair mid out
  have hp : A ◁ B ◁ v ≫ pair K = pair J ≫ v := by
    dsimp only [pair]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      leftUnitor_naturality, Category.assoc, Category.assoc]
  have hm : F.obj A ◁ F.map (B ◁ v) ≫ mid K = mid J ≫ F.map v := by
    dsimp only [mid]
    rw [μ_natural_right_assoc, ← F.map_comp, hp, F.map_comp, Category.assoc]
  dsimp only [out]
  rw [id_tensorHom, id_tensorHom, μ_natural_right_assoc, ← G.map_comp, hm,
    G.map_comp, Category.assoc]

end HodgeAtoms.Stack
