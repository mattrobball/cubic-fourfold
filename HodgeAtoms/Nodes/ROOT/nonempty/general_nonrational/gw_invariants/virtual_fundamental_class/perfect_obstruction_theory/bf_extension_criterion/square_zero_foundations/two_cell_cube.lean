module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# Cubes of 2-isomorphisms in a bicategory

Two squares, connected by a square of their sources, a square of their targets and squares on the two other
sides, form a cube. The cube commutes when the two composite 2-isomorphisms around it are equal.
-/

public section

open CategoryTheory
open scoped Bicategory

namespace HodgeAtoms.Stack

universe w v u

/-- A cube of 2-isomorphisms in a bicategory commutes. The front face is `σ₁ : t ≫ δ₁ ≅ i ≫ k₁`, the back face is
`σ₂ : s ≫ δ₂ ≅ j ≫ k₂`, and the four faces between them are `Θ`, `ε`, `β` and `ew`. -/
def TwoCellCubeCommutes {B : Type u} [Bicategory.{w, v} B] {W₁ D₁ W₂ D₂ A A' C C' : B}
    {δ₁ : W₁ ⟶ D₁} {δ₂ : W₂ ⟶ D₂} {m : W₂ ⟶ W₁} {n : D₂ ⟶ D₁} (ε : m ≫ δ₁ ≅ δ₂ ≫ n)
    {i : A ⟶ A'} {j : C ⟶ C'} {a : C ⟶ A} {b : C' ⟶ A'} (ew : a ≫ i ≅ j ≫ b)
    {t : A ⟶ W₁} {k₁ : A' ⟶ D₁} (σ₁ : t ≫ δ₁ ≅ i ≫ k₁)
    {s : C ⟶ W₂} {k₂ : C' ⟶ D₂} (σ₂ : s ≫ δ₂ ≅ j ≫ k₂)
    (Θ : s ≫ m ≅ a ≫ t) (β : k₂ ≫ n ≅ b ≫ k₁) : Prop :=
  Bicategory.whiskerRightIso Θ δ₁ ≪≫
      (Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ σ₁ ≪≫
        (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso ew _ ≪≫
        Bicategory.associator _ _ _) =
    (Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ ε ≪≫
        (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso σ₂ _ ≪≫
        Bicategory.associator _ _ _) ≪≫ Bicategory.whiskerLeftIso _ β

end HodgeAtoms.Stack
