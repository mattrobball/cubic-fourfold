module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms

/-- The direct sum of two distinguished triangles, with its explicit maps, is distinguished. -/
theorem bigJFixed_sum_triangle {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
    [Pretriangulated C] {T₁ T₂ : Triangle C} (h₁ : T₁ ∈ distTriang C) (h₂ : T₂ ∈ distTriang C) :
    Triangle.mk (biprod.map T₁.mor₁ T₂.mor₁) (biprod.map T₁.mor₂ T₂.mor₂)
      (biprod.desc (T₁.mor₃ ≫ (biprod.inl : T₁.obj₁ ⟶ T₁.obj₁ ⊞ T₂.obj₁)⟦(1 : ℤ)⟧')
        (T₂.mor₃ ≫ (biprod.inr : T₂.obj₁ ⟶ T₁.obj₁ ⊞ T₂.obj₁)⟦(1 : ℤ)⟧')) ∈ distTriang C := by
  let F : WalkingPair → Triangle C := pairFunction T₁ T₂
  have hF : ∀ j, F j ∈ distTriang C := by
    rintro (_ | _)
    exacts [h₁, h₂]
  let e (G : WalkingPair → C) : ∏ᶜ G ≅ G .left ⊞ G .right :=
    { hom := biprod.lift (Pi.π G .left) (Pi.π G .right)
      inv := Pi.lift (fun j => match j with
        | .left => biprod.fst
        | .right => biprod.snd)
      hom_inv_id := by
        apply Pi.hom_ext
        rintro (_ | _) <;> simp
      inv_hom_id := by
        apply biprod.hom_ext <;> simp }
  have p₃ (j) : (productTriangle F).mor₃ ≫ (Pi.π (fun j => (F j).obj₁) j)⟦(1 : ℤ)⟧' =
      Pi.π (fun j => (F j).obj₃) j ≫ (F j).mor₃ := (productTriangle.π F j).comm₃
  refine isomorphic_distinguished _ (productTriangle_distinguished F hF) _
    (Triangle.isoMk _ _ (e fun j => (F j).obj₁) (e fun j => (F j).obj₂)
      (e fun j => (F j).obj₃) ?_ ?_ ?_).symm
  · change (productTriangle F).mor₁ ≫ biprod.lift _ _ =
      biprod.lift _ _ ≫ biprod.map (F .left).mor₁ (F .right).mor₁
    apply biprod.hom_ext <;> simp
  · change (productTriangle F).mor₂ ≫ biprod.lift _ _ =
      biprod.lift _ _ ≫ biprod.map (F .left).mor₂ (F .right).mor₂
    apply biprod.hom_ext <;> simp
  · change (productTriangle F).mor₃ ≫ (biprod.lift (Pi.π (fun j => (F j).obj₁) .left)
        (Pi.π (fun j => (F j).obj₁) .right))⟦(1 : ℤ)⟧' =
      biprod.lift (Pi.π (fun j => (F j).obj₃) .left) (Pi.π (fun j => (F j).obj₃) .right) ≫
        biprod.desc ((F .left).mor₃ ≫ biprod.inl⟦(1 : ℤ)⟧') ((F .right).mor₃ ≫ biprod.inr⟦(1 : ℤ)⟧')
    rw [biprod.lift_desc, biprod.lift_eq, Functor.map_add, Functor.map_comp, Functor.map_comp,
      Preadditive.comp_add, reassoc_of% (p₃ .left), reassoc_of% (p₃ .right)]

end HodgeAtoms
