module

public import Mathlib.CategoryTheory.EqToHom

public section

open CategoryTheory

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

/-- A commuting square of morphisms whose boundary isomorphisms are transported along object
equalities reduces to a heterogeneous equality of the underlying morphisms. -/
theorem heq_of_atlas_square {C : Type*} [Category* C]
    {A A' B B' X X' Y Y' Z Z' : C} (f : X ⟶ Y) (g : X' ⟶ Y')
    (i : B ≅ Z) (j : B' ≅ Z')
    (a : A = A') (b : B = B') (p : A = X) (p' : A' = X')
    (q : Y = Z) (q' : Y' = Z') (r : Z = Z')
    (hi : i.inv ≫ eqToHom b ≫ j.hom = eqToHom r)
    (h : eqToHom a ≫ eqToHom p' ≫ g ≫ eqToHom q' ≫ j.inv =
      (eqToHom p ≫ f ≫ eqToHom q ≫ i.inv) ≫ eqToHom b) : HEq f g := by
  cases a
  cases b
  cases p
  cases p'
  cases q
  cases q'
  cases r
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h hi
  apply heq_of_eq
  have k := congrArg (fun m => m ≫ j.hom) h.symm
  simpa only [Category.assoc, hi, j.inv_hom_id, Category.comp_id] using k

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
