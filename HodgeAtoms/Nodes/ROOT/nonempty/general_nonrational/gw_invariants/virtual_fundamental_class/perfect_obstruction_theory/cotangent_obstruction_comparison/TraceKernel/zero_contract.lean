module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import StacksFrontier.CategoryTheory.Monoidal.RigidShortExact

public section
namespace HodgeAtoms.Stack

open CategoryTheory MonoidalCategory

/-- At degree zero, contraction factors through the transported coevaluation
followed by the single image of the ordinary map on the second factor. -/
theorem traceKernel_zero_contract
    {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (S : C ⥤ D) {V Ω J : C} {X Y A B : D} [ExactPairing (S.obj V) A]
    (t : 𝟙_ D ⟶ X ⊗ Y) (v : X ⟶ S.obj V) (d : Y ⟶ A)
    (m : Y ⟶ S.obj Ω) (j : B ⟶ S.obj J)
    (c : S ⋙ tensorLeft (S.obj V) ≅ tensorLeft V ⋙ S)
    (β : A ⟶ B) (φ : Ω ⟶ J)
    (ht : η_ (S.obj V) A = t ≫ X ◁ d ≫ v ▷ A)
    (hφ : m ≫ S.map φ = d ≫ β ≫ j) :
    tensorLeftHomEquiv (𝟙_ D) (S.obj V) A B ((ρ_ A).hom ≫ β) ≫
        (S.obj V) ◁ j ≫ c.hom.app J =
      t ≫ X ◁ m ≫ v ▷ (S.obj Ω) ≫ c.hom.app Ω ≫ S.map (V ◁ φ) := by
  have hn : S.obj V ◁ S.map φ ≫ c.hom.app J =
      c.hom.app Ω ≫ S.map (V ◁ φ) := c.hom.naturality φ
  rw [Stacks.CategoryTheory.tensorLeftHomEquiv_unit_apply, ht, ← hn]
  simp only [Category.assoc, whisker_exchange_assoc, ← whiskerLeft_comp_assoc, hφ]

end HodgeAtoms.Stack
