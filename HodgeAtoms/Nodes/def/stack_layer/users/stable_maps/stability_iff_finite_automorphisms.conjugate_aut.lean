module

public import Mathlib.AlgebraicGeometry.Scheme

/-!
# Conjugation of scheme automorphisms along an isomorphism

Shared helper for `def.stack_layer.users.stable_maps.stability_iff_finite_automorphisms`.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- **Conjugation fixes points of the image that are fixed pointwise.** If `σ` fixes every
point of `T`, then `φ⁻¹ ≫ σ ≫ φ` fixes every point of `φ(T)`. -/
theorem conjugateAut_apply_eq_of_mem_image
    {X Y : Scheme.{u}} (φ : X ≅ Y) (σ : X ≅ X) {T : Set X}
    (hσ : ∀ x ∈ T, σ.hom x = x)
    {y : Y} (hy : y ∈ (φ.hom : X → Y) '' T) :
    (φ.symm ≪≫ σ ≪≫ φ).hom y = y := by
  obtain ⟨x, hx, rfl⟩ := hy
  have hhom : (φ.symm ≪≫ σ ≪≫ φ).hom = φ.inv ≫ σ.hom ≫ φ.hom := by
    simp [Iso.trans_hom, Iso.symm_hom]
  rw [hhom, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  have hcancel : φ.inv (φ.hom x) = x := by
    rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
    simp
  rw [hcancel, hσ x hx]

/-- **Conjugation preserves the structure morphism.** If `φ : X ≅ Y` lies over `B` and
`σ` is an automorphism of `X` over `B`, then `φ⁻¹ ≫ σ ≫ φ` is an automorphism of `Y`
over `B`. -/
theorem conjugateAut_comp_structure
    {X Y B : Scheme.{u}} {p : X ⟶ B} {q : Y ⟶ B}
    (φ : X ≅ Y) (hφ : φ.hom ≫ q = p)
    (σ : X ≅ X) (hσ : σ.hom ≫ p = p) :
    (φ.symm ≪≫ σ ≪≫ φ).hom ≫ q = q := by
  have hφinv : φ.inv ≫ p = q := by
    rw [← hφ, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, hφ, hσ, hφinv]

end HodgeAtoms.Stack
