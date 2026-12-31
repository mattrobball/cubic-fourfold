module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

/-- The diagonal action on a binary product has the prescribed two projections. -/
theorem exists_modObj_product {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (G X Y : C) [MonObj G] [ModObj G X] [ModObj G Y] :
    ∃ act : ModObj G (X ⊗ Y), act.smul =
      lift (G ◁ fst X Y ≫ γ[G,X]) (G ◁ snd X Y ≫ γ[G,Y]) := by
  let a := lift (G ◁ fst X Y ≫ γ[G,X]) (G ◁ snd X Y ≫ γ[G,Y])
  have unit (Z : C) [ModObj G Z] (p : X ⊗ Y ⟶ Z)
      (hp : a ≫ p = G ◁ p ≫ γ[G,Z]) :
      (η[G] ▷ (X ⊗ Y) ≫ a) ≫ p = (λ_ (X ⊗ Y)).hom ≫ p := by
    have h : η[G] ▷ Z ≫ γ[G,Z] = (λ_ Z).hom := ModObj.one_smul (M := G) Z
    rw [Category.assoc, hp, ← whisker_exchange_assoc, h, leftUnitor_naturality]
  have mul (Z : C) [ModObj G Z] (p : X ⊗ Y ⟶ Z)
      (hp : a ≫ p = G ◁ p ≫ γ[G,Z]) :
      (μ[G] ▷ (X ⊗ Y) ≫ a) ≫ p = ((α_ G G (X ⊗ Y)).hom ≫ G ◁ a ≫ a) ≫ p := by
    have h : μ[G] ▷ Z ≫ γ[G,Z] = (α_ G G Z).hom ≫ G ◁ γ[G,Z] ≫ γ[G,Z] :=
      ModObj.mul_smul (M := G) Z
    simp only [Category.assoc, hp]
    rw [← whisker_exchange_assoc, h, associator_naturality_right_assoc,
      ← whiskerLeft_comp_assoc G a p, hp, whiskerLeft_comp, Category.assoc]
  refine ⟨{ smul := a, one_smul := ?_, mul_smul := ?_ }, rfl⟩
  · exact CartesianMonoidalCategory.hom_ext _ _ (unit X _ (lift_fst _ _)) (unit Y _ (lift_snd _ _))
  · exact CartesianMonoidalCategory.hom_ext _ _ (mul X _ (lift_fst _ _)) (mul Y _ (lift_snd _ _))

end HodgeAtoms.Stack
