module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.CategoryTheory.Retract

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Lifts of the inclusion and projection on two vertices of a distinguished triangle
give a retract of triangles. Normalizing the inclusion leaves both components unchanged
and preserves the vanishing equations for a given endomorphism. -/
theorem bigJFixed_triangle_retract {L T : Triangle C} (hL : L ∈ distTriang C)
    (d : T ⟶ T) (i : L ⟶ T) (r : T ⟶ L)
    (h₂ : i.hom₂ ≫ r.hom₂ = 𝟙 _) (h₃ : i.hom₃ ≫ r.hom₃ = 𝟙 _)
    (hi : i ≫ d = 0) (hr : d ≫ r = 0) :
    ∃ P : Retract L T, P.i.hom₂ = i.hom₂ ∧ P.r.hom₂ = r.hom₂ ∧
      P.i.hom₃ = i.hom₃ ∧ P.r.hom₃ = r.hom₃ ∧ P.i ≫ d = 0 ∧ d ≫ P.r = 0 := by
  have s₂ : IsIso (i ≫ r).hom₂ := by rw [comp_hom₂, h₂]; infer_instance
  have s₃ : IsIso (i ≫ r).hom₃ := by rw [comp_hom₃, h₃]; infer_instance
  have s := Triangle.isIso_of_isIsos (i ≫ r)
    (isIso₁_of_isIso₂₃ _ hL hL s₂ s₃) s₂ s₃
  let P : Retract L T := ⟨inv (i ≫ r) ≫ i, r, by rw [Category.assoc, IsIso.inv_hom_id]⟩
  refine ⟨P, ?_, rfl, ?_, rfl, ?_, hr⟩
  · have e := congrArg TriangleMorphism.hom₂ (IsIso.inv_hom_id (i ≫ r))
    rw [comp_hom₂, comp_hom₂, h₂, Category.comp_id, id_hom₂] at e
    change (inv (i ≫ r) ≫ i).hom₂ = _
    rw [comp_hom₂, e, Category.id_comp]
  · have e := congrArg TriangleMorphism.hom₃ (IsIso.inv_hom_id (i ≫ r))
    rw [comp_hom₃, comp_hom₃, h₃, Category.comp_id, id_hom₃] at e
    change (inv (i ≫ r) ≫ i).hom₃ = _
    rw [comp_hom₃, e, Category.id_comp]
  · change (inv (i ≫ r) ≫ i) ≫ d = 0
    rw [Category.assoc, hi, comp_zero]

end HodgeAtoms.Stack
