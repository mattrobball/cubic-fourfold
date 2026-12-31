module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Iso

public section

open CategoryTheory

namespace HodgeAtoms

/-- An isomorphism intertwining two split idempotents restricts to an isomorphism of their images,
compatible with the inclusions. -/
theorem exists_iso_of_splitIdempotents {C : Type*} [Category C] {A K B M : C} (φ : A ≅ K)
    (i : B ⟶ A) (t : A ⟶ B) (hit : i ≫ t = 𝟙 B) (j : M ⟶ K) (ρ : K ⟶ M) (hjρ : j ≫ ρ = 𝟙 M)
    (h : (t ≫ i) ≫ φ.hom = φ.hom ≫ ρ ≫ j) :
    ∃ ψ : B ≅ M, ψ.hom ≫ j = i ≫ φ.hom := by
  have h1 : i ≫ φ.hom ≫ ρ ≫ j = i ≫ φ.hom := by
    rw [← h, Category.assoc, reassoc_of% hit]
  have h2 : φ.inv ≫ t ≫ i ≫ φ.hom = ρ ≫ j := by
    rw [Iso.inv_comp_eq, ← h, Category.assoc]
  refine ⟨⟨i ≫ φ.hom ≫ ρ, j ≫ φ.inv ≫ t, ?_, ?_⟩, ?_⟩
  · have h3 := congrArg (· ≫ φ.inv ≫ t) h1
    simp only [Category.assoc, Iso.hom_inv_id_assoc] at h3
    simp only [Category.assoc]
    exact h3.trans hit
  · have h3 := congrArg (fun f => j ≫ f ≫ ρ) h2
    simp only [Category.assoc, hjρ, Category.comp_id] at h3
    simp only [Category.assoc]
    exact h3
  · simp only [Category.assoc]
    exact h1

end HodgeAtoms
