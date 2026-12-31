module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

namespace HodgeAtoms

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [HasBinaryBiproducts C]
  [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [HasBinaryBiproducts D]

/-- A contravariant additive functor turns a sum of two objects into a sum, here with the two values
replaced by isomorphic objects. -/
private noncomputable def dualSplitIso (F : Cᵒᵖ ⥤ D) [F.Additive] {X₁ X₂ : C} {E₁ E₂ : D}
    (t₁ : E₁ ≅ F.obj (op X₁)) (t₂ : E₂ ≅ F.obj (op X₂)) : F.obj (op (X₁ ⊞ X₂)) ≅ E₁ ⊞ E₂ where
  hom := biprod.lift (F.map biprod.inl.op ≫ t₁.inv) (F.map biprod.inr.op ≫ t₂.inv)
  inv := biprod.desc (t₁.hom ≫ F.map biprod.fst.op) (t₂.hom ≫ F.map biprod.snd.op)
  hom_inv_id := by
    rw [biprod.lift_desc]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← F.map_comp, ← op_comp, ← F.map_add,
      ← op_add, biprod.total, op_id, F.map_id]
  inv_hom_id := by
    ext <;> simp [← F.map_comp_assoc, ← op_comp]

/-- The dual of a triangle `X₀ ⟶ X₁ ⊞ X₂ ⟶ V`, with the duals of its terms replaced by isomorphic
objects: a contravariant additive functor for which the image of the triangle is distinguished
gives a triangle `Ω ⟶ E₁ ⊞ E₂ ⟶ E` whose maps are the duals of the components. -/
theorem dual_split_triangle (F : Cᵒᵖ ⥤ D) [F.Additive] {X₀ X₁ X₂ V : C} {E E₁ E₂ Ω : D}
    (r₁ : X₀ ⟶ X₁) (r₂ : X₀ ⟶ X₂) (v₁ : X₁ ⟶ V) (v₂ : X₂ ⟶ V)
    (h : ∃ δ : F.obj (op X₀) ⟶ (F.obj (op V))⟦(1 : ℤ)⟧,
      Triangle.mk (F.map (biprod.desc v₁ (-v₂)).op) (F.map (biprod.lift r₁ r₂).op) δ ∈ distTriang D)
    (t : E ≅ F.obj (op X₀)) (t₁ : E₁ ≅ F.obj (op X₁)) (t₂ : E₂ ≅ F.obj (op X₂))
    (s : Ω ≅ F.obj (op V)) :
    ∃ δ : E ⟶ Ω⟦(1 : ℤ)⟧,
      Triangle.mk (biprod.lift (s.hom ≫ F.map v₁.op ≫ t₁.inv) (-(s.hom ≫ F.map v₂.op ≫ t₂.inv)))
        (biprod.desc (t₁.hom ≫ F.map r₁.op ≫ t.inv) (t₂.hom ≫ F.map r₂.op ≫ t.inv)) δ ∈
          distTriang D := by
  obtain ⟨δ, hδ⟩ := h
  refine ⟨t.hom ≫ δ ≫ s.inv⟦(1 : ℤ)⟧', ?_⟩
  refine isomorphic_distinguished _ hδ _
    (Triangle.isoMk _ _ s (dualSplitIso F t₁ t₂).symm t ?_ ?_ ?_)
  · have h₁ : F.map (biprod.desc v₁ (-v₂)).op ≫ F.map biprod.inl.op = F.map v₁.op := by
      rw [← F.map_comp, ← op_comp, biprod.inl_desc]
    have h₂ : F.map (biprod.desc v₁ (-v₂)).op ≫ F.map biprod.inr.op = -F.map v₂.op := by
      rw [← F.map_comp, ← op_comp, biprod.inr_desc, op_neg, F.map_neg]
    rw [Iso.symm_hom, Iso.comp_inv_eq]
    dsimp only [Triangle.mk_obj₁, Triangle.mk_obj₂, Triangle.mk_mor₁, dualSplitIso]
    ext
    · simp only [biprod.lift_fst, Category.assoc, reassoc_of% h₁]
    · simp only [biprod.lift_snd, Category.assoc, reassoc_of% h₂, Preadditive.neg_comp,
        Preadditive.comp_neg]
  · have h₁ : F.map biprod.fst.op ≫ F.map (biprod.lift r₁ r₂).op = F.map r₁.op := by
      rw [← F.map_comp, ← op_comp, biprod.lift_fst]
    have h₂ : F.map biprod.snd.op ≫ F.map (biprod.lift r₁ r₂).op = F.map r₂.op := by
      rw [← F.map_comp, ← op_comp, biprod.lift_snd]
    dsimp only [Triangle.mk_obj₂, Triangle.mk_obj₃, Triangle.mk_mor₂, dualSplitIso, Iso.symm_hom]
    ext
    · simp only [biprod.inl_desc_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, h₁]
    · simp only [biprod.inr_desc_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, h₂]
  · have hs : (shiftFunctor D (1 : ℤ)).map s.inv ≫ (shiftFunctor D (1 : ℤ)).map s.hom = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.inv_hom_id]
      exact CategoryTheory.Functor.map_id _ _
    change (t.hom ≫ δ ≫ (shiftFunctor D (1 : ℤ)).map s.inv) ≫ (shiftFunctor D (1 : ℤ)).map s.hom =
      t.hom ≫ δ
    rw [Category.assoc, Category.assoc, hs, Category.comp_id]

end HodgeAtoms
