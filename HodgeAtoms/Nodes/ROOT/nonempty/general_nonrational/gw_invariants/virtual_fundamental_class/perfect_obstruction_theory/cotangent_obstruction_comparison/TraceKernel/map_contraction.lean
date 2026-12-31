module

public import Mathlib.CategoryTheory.Monoidal.Functor

public section
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal Functor.LaxMonoidal
namespace HodgeAtoms.Stack

theorem traceKernel_map_contraction
    {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] {X W Y K : C} {V H : D}
    (t : 𝟙_ C ⟶ W ⊗ K) (e : X ⊗ W ⟶ Y)
    (v : F.obj W ⟶ V) (y : F.obj Y ⟶ H) (p : F.obj X ⊗ V ⟶ H)
    (he : F.map e ≫ y = δ F X W ≫ F.obj X ◁ v ≫ p) :
    F.map ((ρ_ X).inv ≫ X ◁ t ≫ (α_ X W K).inv ≫ e ▷ K) ≫
        δ F Y K ≫ y ▷ F.obj K =
      (ρ_ (F.obj X)).inv ≫
        F.obj X ◁ (ε F ≫ F.map t ≫ δ F W K ≫ v ▷ F.obj K) ≫
        (α_ (F.obj X) V (F.obj K)).inv ≫ p ▷ F.obj K := by
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  rw [← δ_natural_left_assoc, ← comp_whiskerRight, he, comp_whiskerRight,
    comp_whiskerRight, ← Functor.OplaxMonoidal.associativity_inv_assoc,
    ← δ_natural_right_assoc]
  rw [Functor.OplaxMonoidal.right_unitality, Category.assoc, Category.assoc (δ F X (𝟙_ C)), ← whiskerLeft_comp_assoc _ (η F), Functor.Monoidal.η_ε_assoc]
  simp only [Category.assoc, whiskerLeft_comp,
    associator_inv_naturality_middle_assoc]

end HodgeAtoms.Stack
