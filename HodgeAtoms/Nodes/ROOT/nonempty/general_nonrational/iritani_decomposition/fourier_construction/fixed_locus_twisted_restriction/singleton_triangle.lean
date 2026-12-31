module
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms

universe v u

/-- With no arms there is only one restriction and no node. Its triangle
retains the specified restriction at the centre. -/
theorem bigJFixed_singleton_triangle {D : Type u} [Category.{v} D] [HasZeroObject D]
    [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, Functor.Additive (shiftFunctor D n)]
    [Pretriangulated D] (A : D) (B : Fin 1 → D) (C : Fin 0 → D)
    [HasBiproduct B] [HasBiproduct C] (e : A ≅ B 0) :
    ∃ (r : ∀ i, A ⟶ B i) (δ : ⨁ C ⟶ A⟦(1 : ℤ)⟧), r 0 = e.hom ∧
      ∀ b : ⨁ B ⟶ ⨁ C, Triangle.mk (biproduct.lift r) b δ ∈ distTriang D := by
  let r : ∀ i, A ⟶ B i := fun i => e.hom ≫ eqToHom (congrArg B (Subsingleton.elim 0 i))
  have hr : r 0 = e.hom := Category.comp_id _
  refine ⟨r, 0, hr, fun b => ?_⟩
  apply (Triangle.distinguished_iff_of_isZero₃ _ (TauCeti.isZero_biproduct_of_isEmpty C)).mpr
  change IsIso (biproduct.lift r)
  refine ⟨biproduct.π B 0 ≫ e.inv, ?_, ?_⟩
  · rw [← Category.assoc, biproduct.lift_π, hr, e.hom_inv_id]
  · apply biproduct.hom_ext
    intro j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [Category.assoc, biproduct.lift_π, hr, Category.assoc, e.inv_hom_id, Category.comp_id,
      Category.id_comp]

end HodgeAtoms
