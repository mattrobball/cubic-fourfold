module
public import Mathlib.CategoryTheory.Comma.Over.Basic
import StacksFrontier.CategoryTheory.TwoFibreProductOverRelocalize
public section
open CategoryTheory
namespace HodgeAtoms

/-- The inverse of an isomorphism over the identity in a slice is transport. -/
theorem mixedOverInvTransport {C : Type*} [Category* C] {S : C}
    {x y : Over S} (e : x ≅ y) (he : ∃ h, (Over.forget S).map e.hom = eqToHom h) :
    ∃ h, e.inv = eqToHom h := by
  obtain ⟨h,hh⟩ := he
  have p := Stacks.CategoryTheory.Over.eq_of_hom_left_eq_eqToHom e.hom h hh
  subst y
  have hi : e.hom = 𝟙 x := by
    apply (Over.forget S).map_injective
    rw [hh, eqToHom_refl, (Over.forget S).map_id]
  exact ⟨rfl, by simpa [hi] using e.inv_hom_id⟩

/-- Cancel the outer markings of the comparison square after transporting
the base and the strict projection. -/
theorem mixedSquareCancel {C B D : Type*} [Category* C] [Category* B] [Category* D]
    {x y z : C} (q : x ≅ y) (L : B ⥤ C) (R : D ⥤ B) {P : D ⥤ C}
    (h : P = R ⋙ L) (u : D) {b : B} (e : z ≅ L.obj b)
    (r : y ⟶ P.obj u) (s : R.obj u ⟶ b) (p : R.obj u = b)
    (hs : s = eqToHom p) (f : x ⟶ z)
    (hf : f = q.hom ≫ r ≫ (eqToIso h).hom.app u ≫ L.map s ≫ e.inv) :
    q.inv ≫ f ≫ e.hom = r ≫ eqToHom (CategoryTheory.Functor.congr_obj h u) ≫
      L.map (eqToHom p) := by
  subst s P
  simp [hf]
end HodgeAtoms
