module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# The action of endomorphisms of the tensor unit

An endomorphism `s` of the unit of a monoidal category acts on every object `X` by
`X ≅ 𝟙 ⊗ X ⟶ 𝟙 ⊗ X ≅ X`. This action is natural in `X`, is preserved by monoidal functors, and is
computed degree by degree on complexes.
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace HodgeAtoms

/-- The action of an endomorphism of the tensor unit is natural. -/
theorem unit_action_naturality {C : Type*} [Category* C] [MonoidalCategory C]
    (s : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (f : X ⟶ Y) :
    ((λ_ X).inv ≫ (s ▷ X) ≫ (λ_ X).hom) ≫ f = f ≫ (λ_ Y).inv ≫ (s ▷ Y) ≫ (λ_ Y).hom := by
  rw [Category.assoc, Category.assoc, ← leftUnitor_naturality, ← whisker_exchange_assoc,
    leftUnitor_inv_naturality_assoc]

/-- A monoidal functor sends the action of `s` to the action of the endomorphism of the unit
obtained from `s`. -/
theorem map_unit_action {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D]
    [MonoidalCategory D] (L : C ⥤ D) [L.Monoidal] (s : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    L.map ((λ_ X).inv ≫ (s ▷ X) ≫ (λ_ X).hom) =
      (λ_ (L.obj X)).inv ≫ ((Functor.LaxMonoidal.ε L ≫ L.map s ≫ Functor.OplaxMonoidal.η L) ▷
        L.obj X) ≫ (λ_ (L.obj X)).hom := by
  rw [Functor.map_comp, Functor.map_comp, Functor.Monoidal.map_leftUnitor_inv,
    Functor.Monoidal.map_leftUnitor, Functor.Monoidal.map_whiskerRight]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, comp_whiskerRight]

section Complexes

open HomologicalComplex

variable {A : Type*} [Category* A] [MonoidalCategory A] [Preadditive A] [HasZeroObject A]
  [(curriedTensor A).Additive] [∀ X : A, ((curriedTensor A).obj X).Additive]
  [∀ X₁ X₂ : GradedObject ℤ A, GradedObject.HasTensor X₁ X₂]
  [∀ X, PreservesColimit (Functor.empty.{0} A) ((curriedTensor A).obj X)]
  [∀ X, PreservesColimit (Functor.empty.{0} A) ((curriedTensor A).flip.obj X)]
  [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ A, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

/-- On complexes, an endomorphism of the unit placed in degree zero acts degree by degree. -/
theorem cochain_unit_action_f (t : 𝟙_ A ⟶ 𝟙_ A) (X : CochainComplex A ℤ) (n : ℤ) :
    ((λ_ X).inv ≫ (((single A (ComplexShape.up ℤ) 0).map t : 𝟙_ (CochainComplex A ℤ) ⟶
      𝟙_ (CochainComplex A ℤ)) ▷ X) ≫ (λ_ X).hom).f n =
      (λ_ (X.X n)).inv ≫ (t ▷ X.X n) ≫ (λ_ (X.X n)).hom := by
  have h : (λ_ X).inv.f n ≫ (((single A (ComplexShape.up ℤ) 0).map t :
      𝟙_ (CochainComplex A ℤ) ⟶ 𝟙_ (CochainComplex A ℤ)) ▷ X).f n =
      ((λ_ (X.X n)).inv ≫ (t ▷ X.X n) ≫ (λ_ (X.X n)).hom) ≫ (λ_ X).inv.f n := by
    change (leftUnitor' X).inv n ≫ (mapBifunctorMap ((single A (ComplexShape.up ℤ) 0).map t)
      (𝟙 X) (curriedTensor A) (ComplexShape.up ℤ)).f n = _ ≫ (leftUnitor' X).inv n
    rw [leftUnitor'_inv, Category.assoc, Category.assoc, ι_mapBifunctorMap, id_f,
      CategoryTheory.Functor.map_id, Category.id_comp]
    change _ ≫ _ ≫ ((single A (ComplexShape.up ℤ) 0).map t).f 0 ▷ X.X n ≫ _ = _
    rw [single_map_f_self]
    simp only [comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc]
  have h2 : (λ_ X).inv.f n ≫ (λ_ X).hom.f n = 𝟙 _ := by
    rw [← comp_f, Iso.inv_hom_id, id_f]
  rw [comp_f, comp_f, ← Category.assoc, h, Category.assoc, h2, Category.comp_id]

end Complexes

end HodgeAtoms
