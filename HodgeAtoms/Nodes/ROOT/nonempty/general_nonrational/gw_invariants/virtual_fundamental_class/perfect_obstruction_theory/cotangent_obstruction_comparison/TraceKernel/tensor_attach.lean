module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Functor
public section
namespace HodgeAtoms.Stack
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal

@[blueprint "HodgeAtoms.Stack.dmTraceKernel_tensor_attach"]
theorem dmTraceKernel_tensor_attach
    {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.OplaxMonoidal] {V X N Z : C} {V₁ X₁ N₁ Z₁ : D}
    (p : X ⟶ N) (q : X₁ ⟶ N₁) (m : F.obj V ⟶ V₁)
    (z : F.obj N ⟶ N₁) (l : F.obj X ⟶ X₁) (w : F.obj Z ⟶ Z₁)
    (c : V ⊗ N ⟶ Z) (c₁ : V₁ ⊗ N₁ ⟶ Z₁)
    (ht : F.map c ≫ w = δ F V N ≫ (m ⊗ₘ z) ≫ c₁)
    (hz : F.map p ≫ z = l ≫ q) :
    F.map ((V ◁ p) ≫ c) ≫ w = δ F V X ≫ (m ⊗ₘ l) ≫ (V₁ ◁ q) ≫ c₁ := by
  rw [F.map_comp, Category.assoc, ht, ← id_tensorHom V p,
    ← δ_natural_assoc, CategoryTheory.Functor.map_id, tensorHom_comp_tensorHom_assoc,
    Category.id_comp, hz, ← id_tensorHom V₁ q, tensorHom_comp_tensorHom_assoc, Category.comp_id]
end HodgeAtoms.Stack
