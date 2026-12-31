module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# The restriction of an action to a stable subobject
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe v u

namespace HodgeAtoms

/-- An action of a monoid object restricts to a subobject which it preserves. -/
theorem exists_modObj_of_mono {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    {T X Y : C} [MonObj T] [ModObj T X] (m : Y ⟶ X) [Mono m] (a : T ⊗ Y ⟶ Y)
    (ha : a ≫ m = (T ◁ m) ≫ (γ[T, X] : T ⊗ X ⟶ X)) :
    ∃ _ : ModObj T Y, IsModHom T m := by
  have h1 : η[T] ▷ Y ≫ a = (λ_ Y).hom := by
    rw [← cancel_mono m, Category.assoc, ha, ← whisker_exchange_assoc, ModObj.one_smul_self,
      leftUnitor_naturality]
  have h2 : μ[T] ▷ Y ≫ a = (α_ T T Y).hom ≫ T ◁ a ≫ a := by
    rw [← cancel_mono m, Category.assoc, Category.assoc, Category.assoc, ha,
      ← whisker_exchange_assoc, ModObj.mul_smul_self, ← whiskerLeft_comp_assoc, ha]
    simp
  let act : ModObj T Y := { smul := a, one_smul := h1, mul_smul := h2 }
  exact ⟨act, ⟨ha⟩⟩

/-- Let `f : D ⟶ Y'` be equivariant for a monoid object `D`, let `E : T ⟶ D` be a homomorphism and
let `Y ≅ Y'`. If `T` embeds equivariantly in `X` through `Y`, then the action of `T` on `Y` coming
from the action of `D` agrees on `T` with the action on `X`. -/
theorem whiskerLeft_comp_transported_action {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] {T D Y Y' X : C} [MonObj T] [MonObj D] [ModObj D Y']
    [ModObj T X] (E : T ⟶ D) [IsMonHom E] (f : D ⟶ Y')
    (hf : (D ◁ f) ≫ (γ[D, Y'] : D ⊗ Y' ⟶ Y') = μ[D] ≫ f) (c : Y ≅ Y') (m : Y ⟶ X)
    (emb : T ⟶ X) (hemb : (T ◁ emb) ≫ (γ[T, X] : T ⊗ X ⟶ X) = μ[T] ≫ emb)
    (hk : (E ≫ f ≫ c.inv) ≫ m = emb) :
    (T ◁ (E ≫ f ≫ c.inv)) ≫
        ((E ▷ Y) ≫ (D ◁ c.hom) ≫ (γ[D, Y'] : D ⊗ Y' ⟶ Y') ≫ c.inv) ≫ m =
      (T ◁ (E ≫ f ≫ c.inv)) ≫ (T ◁ m) ≫ (γ[T, X] : T ⊗ X ⟶ X) := by
  have h1 : (T ◁ (E ≫ f ≫ c.inv)) ≫ (E ▷ Y) ≫ (D ◁ c.hom) =
      (E ▷ T) ≫ (D ◁ E) ≫ (D ◁ f) := by
    rw [whisker_exchange_assoc, ← whiskerLeft_comp, ← whiskerLeft_comp]
    simp
  have h2 : (E ▷ T) ≫ (D ◁ E) ≫ μ[D] = μ[T] ≫ E := by
    rw [IsMonHom.mul_hom, tensorHom_def, Category.assoc]
  rw [← whiskerLeft_comp_assoc, hk, hemb]
  calc _ = ((T ◁ (E ≫ f ≫ c.inv)) ≫ (E ▷ Y) ≫ (D ◁ c.hom)) ≫
        (γ[D, Y'] : D ⊗ Y' ⟶ Y') ≫ c.inv ≫ m := by simp only [Category.assoc]
    _ = ((E ▷ T) ≫ (D ◁ E)) ≫ ((D ◁ f) ≫ (γ[D, Y'] : D ⊗ Y' ⟶ Y')) ≫ c.inv ≫ m := by
        rw [h1]
        simp only [Category.assoc]
    _ = ((E ▷ T) ≫ (D ◁ E) ≫ μ[D]) ≫ f ≫ c.inv ≫ m := by
        rw [hf]
        simp only [Category.assoc]
    _ = μ[T] ≫ emb := by
        rw [h2, ← hk]
        simp only [Category.assoc]

end HodgeAtoms
