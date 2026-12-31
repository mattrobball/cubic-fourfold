module
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Biproducts

public section
open CategoryTheory
namespace HodgeAtoms
variable {C D : Type*} [Category C] [Preadditive C] [Category D] [Preadditive D]
    {J : Type} [Fintype J] {M N : C} {A B : J → C}

/-- An additive functor transports a family of orthogonal summands. -/
theorem seidelMapBasis (P : C ⥤ D) [P.Additive] (i : ∀ j, A j ⟶ M) (r : ∀ j, M ⟶ A j)
    (hi : ∀ j, i j ≫ r j = 𝟙 _) (ho : ∀ j k, j ≠ k → i j ≫ r k = 0)
    (hr : ∑ j, r j ≫ i j = 𝟙 _) :
    (∀ j, P.map (i j) ≫ P.map (r j) = 𝟙 _) ∧
    (∀ j k, j ≠ k → P.map (i j) ≫ P.map (r k) = 0) ∧
    (∑ j, P.map (r j) ≫ P.map (i j) = 𝟙 _) := by
  refine ⟨fun j => ?_, fun j k h => ?_, ?_⟩
  · rw [← P.map_comp, hi, P.map_id]
  · rw [← P.map_comp, ho _ _ h, P.map_zero]
  · simp_rw [← P.map_comp, ← P.map_sum, hr, P.map_id]

/-- A family of inclusions whose projectors sum to the identity detects equality. -/
theorem seidelMatrixExt (i : ∀ j, A j ⟶ M) (r : ∀ j, M ⟶ A j)
    (hr : ∑ j, r j ≫ i j = 𝟙 _) {f g : M ⟶ N} (h : ∀ j, i j ≫ f = i j ≫ g) :
    f = g := by
  have hh := congrArg (fun t => ∑ j, r j ≫ t j) (funext h)
  dsimp only at hh
  simp_rw [← Category.assoc, ← Preadditive.sum_comp, hr, Category.id_comp] at hh
  exact hh

/-- Extend a system of arrows out of orthogonal summands by summing over projections. -/
theorem seidelMatrixHom (i : ∀ j, A j ⟶ M) (r : ∀ j, M ⟶ A j)
    (hi : ∀ j, i j ≫ r j = 𝟙 _) (ho : ∀ j k, j ≠ k → i j ≫ r k = 0)
    (f : ∀ j, A j ⟶ N) : ∃ g : M ⟶ N, ∀ j, i j ≫ g = f j := by
  refine ⟨∑ j, r j ≫ f j, fun j => ?_⟩
  rw [Preadditive.comp_sum, Finset.sum_eq_single j]
  · rw [← Category.assoc, hi, Category.id_comp]
  · intro k _ h
    rw [← Category.assoc, ho j k h.symm, Limits.zero_comp]
  · simp

/-- Isomorphisms matching the summands of two orthogonal decompositions
extend to an isomorphism on their total objects. -/
theorem seidelMatrixIso (i : ∀ j, A j ⟶ M) (r : ∀ j, M ⟶ A j)
    (hi : ∀ j, i j ≫ r j = 𝟙 _) (ho : ∀ j k, j ≠ k → i j ≫ r k = 0)
    (hr : ∑ j, r j ≫ i j = 𝟙 _)
    (u : ∀ j, B j ⟶ N) (v : ∀ j, N ⟶ B j)
    (hu : ∀ j, u j ≫ v j = 𝟙 _) (hz : ∀ j k, j ≠ k → u j ≫ v k = 0)
    (hv : ∑ j, v j ≫ u j = 𝟙 _) (e : ∀ j, A j ≅ B j) :
    ∃ g : M ≅ N, ∀ j, i j ≫ g.hom = (e j).hom ≫ u j := by
  obtain ⟨f,hf⟩ := seidelMatrixHom i r hi ho fun j => (e j).hom ≫ u j
  obtain ⟨g,hg⟩ := seidelMatrixHom u v hu hz fun j => (e j).inv ≫ i j
  refine ⟨⟨f,g,?_,?_⟩,hf⟩
  · apply seidelMatrixExt i r hr
    intro j
    rw [← Category.assoc, hf, Category.assoc, hg, Iso.hom_inv_id_assoc, Category.comp_id]
  · apply seidelMatrixExt u v hv
    intro j
    rw [← Category.assoc, hg, Category.assoc, hf, Iso.inv_hom_id_assoc, Category.comp_id]

end HodgeAtoms
