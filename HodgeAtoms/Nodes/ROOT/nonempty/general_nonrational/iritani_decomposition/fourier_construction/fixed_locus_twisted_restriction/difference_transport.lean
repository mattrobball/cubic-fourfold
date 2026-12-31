module
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.EqToHom

public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms

/-- Transport an intertwining endomorphism and its vanishing on the
base term through the identification of two presentations. -/
theorem bigJFixed_difference_transport {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms D] (F : C ⥤ D)
    {U V W S : C} (a : U ⟶ V) (b : U ⟶ W) (f : S ⟶ W) (h : W = V)
    (hb : a = b ≫ eqToHom h)
    (d : F.obj U ⟶ F.obj U) (k : F.obj V ⟶ F.obj V)
    (he : d ≫ F.map a = F.map a ≫ k) (hk : F.map (f ≫ eqToHom h) ≫ k = 0) :
    ∃ t : F.obj W ⟶ F.obj W, d ≫ F.map b = F.map b ≫ t ∧ F.map f ≫ t = 0 := by
  subst V
  rw [eqToHom_refl, Category.comp_id] at hb hk
  exact ⟨k,hb ▸ he,hk⟩
end HodgeAtoms
