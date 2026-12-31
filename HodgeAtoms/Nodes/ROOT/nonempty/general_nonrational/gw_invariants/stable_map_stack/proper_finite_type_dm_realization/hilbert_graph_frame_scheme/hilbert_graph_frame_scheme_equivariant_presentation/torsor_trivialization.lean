module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

universe v u

/-- A module object over a monoid object with a point whose action on test points is simply
transitive is isomorphic to the monoid object, with the point going to the unit and the action
going to multiplication. -/
@[blueprint "exists_iso_of_existsUnique_smul"]
theorem exists_iso_of_existsUnique_smul {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] {G M : C} [MonObj G] [a : ModObj G M] (p₀ : 𝟙_ C ⟶ M)
    (h : ∀ (S : C) (x y : S ⟶ M), ∃! g : S ⟶ G, g • x = y) :
    ∃ i : M ≅ G, p₀ ≫ i.hom = 1 ∧
      a.smul ≫ i.hom = (G ◁ i.hom) ≫ MonObj.mul := by
  obtain ⟨g₁, hg₁, -⟩ := h M (toUnit M ≫ p₀) (𝟙 M)
  have key : ∀ {S : C} (f : S ⟶ M), (f ≫ g₁) • (toUnit S ≫ p₀) = f := by
    intro S f
    have e : toUnit S ≫ p₀ = f ≫ (toUnit M ≫ p₀) := by
      rw [comp_toUnit_assoc]
    rw [e, ← ModObj.comp_smul, hg₁, Category.comp_id]
  have cancel : ∀ {S : C} (g g' : S ⟶ G), g • (toUnit S ≫ p₀) = g' • (toUnit S ≫ p₀) →
      g = g' := by
    intro S g g' hgg
    exact (h S (toUnit S ≫ p₀) (g' • (toUnit S ≫ p₀))).unique hgg rfl
  let o : G ⟶ M := (𝟙 G) • (toUnit G ≫ p₀)
  have oi : g₁ ≫ o = 𝟙 M := by
    have e : g₁ ≫ o = g₁ • (toUnit M ≫ p₀) := by
      dsimp only [o]
      rw [ModObj.comp_smul, Category.comp_id, comp_toUnit_assoc]
    rw [e, hg₁]
  have io : o ≫ g₁ = 𝟙 G := by
    apply cancel
    rw [key]
  let i : M ≅ G := ⟨g₁, o, oi, io⟩
  refine ⟨i, ?_, ?_⟩
  · change p₀ ≫ g₁ = 1
    apply cancel
    rw [key, one_smul]
    rw [toUnit_unit, Category.id_comp]
  · change a.smul ≫ g₁ = (G ◁ g₁) ≫ MonObj.mul
    have hsmul : a.smul = (fst G M) • (snd G M) := by
      rw [Hom.smul_def, lift_fst_snd, Category.id_comp]
    have hmul : (G ◁ g₁) ≫ MonObj.mul = (fst G M) * (snd G M ≫ g₁) := by
      rw [Hom.mul_def]
      congr 1
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hmul, hsmul]
    apply cancel
    rw [key, mul_smul]
    exact congrArg (fst G M • ·) (key (snd G M)).symm

end HodgeAtoms
