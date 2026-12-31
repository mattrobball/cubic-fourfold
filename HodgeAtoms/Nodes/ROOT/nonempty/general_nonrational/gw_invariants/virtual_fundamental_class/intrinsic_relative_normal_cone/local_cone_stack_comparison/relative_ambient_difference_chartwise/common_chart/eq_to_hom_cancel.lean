module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Iso

public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe v u

/-- If two equations express the same composite with a morphism `v` on the left and the same
morphism on the left of `v`, and `v` is an isomorphism, then the two right factors agree up to
transport along the equalities in the equations. -/
theorem eqToHom_cancel_of_iso
    {C : Type u} [Category.{v} C]
    {V0 U0 U1 V1 X0 X1 X0' X1' : C}
    (u : U0 ⟶ U1) (v : V0 ⟶ V1) [IsIso v]
    (x : X0 ⟶ X1) (x' : X0' ⟶ X1')
    {a1 b1 : V0 = U0} {a2 : V1 = X0} {b2 : V1 = X0'}
    {a3 : X1 = U1} {b3 : X1' = U1}
    (h1 : eqToHom a1 ≫ u = v ≫ eqToHom a2 ≫ x ≫ eqToHom a3)
    (h2 : eqToHom b1 ≫ u = v ≫ eqToHom b2 ≫ x' ≫ eqToHom b3) :
    x' = eqToHom (b2.symm.trans a2) ≫ x ≫ eqToHom (a3.trans b3.symm) := by
  have ha : (eqToHom a1 : V0 ⟶ U0) = eqToHom b1 :=
    congrArg eqToHom (Subsingleton.elim a1 b1)
  rw [ha] at h1
  have hAB : (eqToHom a2 ≫ x ≫ eqToHom a3) =
      (eqToHom b2 ≫ x' ≫ eqToHom b3) := by
    have h := h1.symm.trans h2
    have h' := congrArg (fun f => CategoryTheory.inv v ≫ f) h
    simpa only [Category.assoc, IsIso.inv_hom_id_assoc] using h'
  calc
    x' = eqToHom b2.symm ≫ (eqToHom b2 ≫ x' ≫ eqToHom b3) ≫ eqToHom b3.symm := by
      simp only [← Category.assoc, CategoryTheory.eqToHom_trans,
        CategoryTheory.eqToHom_refl, Category.id_comp]
      rw [Category.assoc, CategoryTheory.eqToHom_trans, CategoryTheory.eqToHom_refl,
        Category.comp_id]
    _ = eqToHom b2.symm ≫ (eqToHom a2 ≫ x ≫ eqToHom a3) ≫ eqToHom b3.symm := by
      rw [hAB]
    _ = eqToHom (b2.symm.trans a2) ≫ x ≫ eqToHom (a3.trans b3.symm) := by
      calc
        eqToHom b2.symm ≫ (eqToHom a2 ≫ x ≫ eqToHom a3) ≫ eqToHom b3.symm
            = (eqToHom b2.symm ≫ eqToHom a2) ≫ x ≫
                (eqToHom a3 ≫ eqToHom b3.symm) := by
              simp only [Category.assoc]
        _ = eqToHom (b2.symm.trans a2) ≫ x ≫ eqToHom (a3.trans b3.symm) := by
              rw [CategoryTheory.eqToHom_trans, CategoryTheory.eqToHom_trans]

end HodgeAtoms.Stack

